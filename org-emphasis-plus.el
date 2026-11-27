;;; org-emphasis-plus.el --- Space-free CJK emphasis support for Org mode -*- lexical-binding: t; -*-

;; Copyright (C) 2026 Randolph

;; Author: Randolph
;; Version: 0.1.0
;; Package-Requires: ((emacs "28.1") (org "9.6"))
;; Keywords: outlines, wp, convenience
;; URL: https://github.com/wowhxj/org-emphasis-plus

;; This file is not part of GNU Emacs.

;; This program is free software; you can redistribute it and/or modify
;; it under the terms of the GNU General Public License as published by
;; the Free Software Foundation, either version 3 of the License, or
;; (at your option) any later version.

;; This program is distributed in the hope that it will be useful,
;; but WITHOUT ANY WARRANTY; without even the implied warranty of
;; MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
;; GNU General Public License for more details.

;; You should have received a copy of the GNU General Public License
;; along with this program.  If not, see <https://www.gnu.org/licenses/>.

;;; Commentary:

;; Org mode's emphasis syntax requires ASCII whitespace or ASCII punctuation
;; around emphasis markers (*bold*, /italic/, _underline_, +strike+,
;; =verbatim=, ~code~).  In Chinese and other CJK text where words are not
;; separated by spaces, writing `我们的=强调=可以被渲染` fails to fontify and
;; fails to export.
;;
;; `org-emphasis-plus-mode' solves this cleanly across all layers:
;;
;; 1. Font-lock rendering (`org-do-emphasis-faces'):
;;    Extends emphasis boundaries to include CJK characters and Chinese/fullwidth
;;    punctuation, while fixing the closing-marker re-entry bug that causes text
;;    between consecutive space-free emphasis spans to be highlighted by mistake.
;;    Nested emphasis inside non-verbatim spans is also properly fontified.
;;
;; 2. AST parsing and export (`org-element--parse-generic-emphasis'):
;;    Org 9.7+ hardcodes emphasis boundaries in `org-element--parse-generic-emphasis',
;;    ignoring `org-emphasis-regexp-components'.  This package synchronizes the
;;    parser with the same boundary rules so HTML, LaTeX, Markdown, ox-hugo, and
;;    `org-element-context' all recognize space-free CJK emphasis consistently.
;;
;; 3. Interactive editing (`org-emphasize'):
;;    Updates `org-emphasis-regexp-components' so `org-emphasize' does not insert
;;    unwanted spaces around CJK text.
;;
;; 4. Zero-overhead teardown:
;;    Disabling `org-emphasis-plus-mode' removes all advice, restores the original
;;    `org-emphasis-regexp-components', and refreshes Org caches and font-lock.
;;
;; 5. Zero-width space (U+200B) migration tools:
;;    Provides interactive commands to count and clean legacy U+200B characters
;;    next to emphasis markers in a buffer or directory.

;;; Code:

(require 'org)
(require 'org-element)

(declare-function org-element-cache-reset "org-element" (&optional all no-persistence))
(declare-function org-element-deferred-create "org-element-ast" (auto-resolve fun &rest args))
(declare-function org-element--substring "org-element" (begin end node))
(declare-function org-rear-nonsticky-at "org" (pos))

;;; Customization

(defgroup org-emphasis-plus nil
  "Space-free CJK emphasis support for Org mode."
  :group 'org-appearance
  :prefix "org-emphasis-plus-")

(defconst org-emphasis-plus-default-cjk-chars
  (concat
   ;; CJK Unified Ideographs & Extension A & Compatibility Ideographs
   "\u4e00-\u9fff"
   "\u3400-\u4dbf"
   "\uf900-\ufaff"
   ;; Hiragana, Katakana, Hangul Syllables
   "\u3040-\u309f"
   "\u30a0-\u30ff"
   "\uac00-\ud7af"
   ;; CJK Symbols and Punctuation, Halfwidth and Fullwidth Forms
   "\u3000-\u303f"
   "\uff00-\uffef"
   ;; Common Chinese/typographic punctuation outside the blocks above
   "\u2013\u2014\u2018\u2019\u201c\u201d\u2022\u2026\u00b7")
  "Default CJK characters and Chinese/fullwidth punctuation for emphasis borders.
Formatted for inclusion inside a regexp character alternative `[...]'.")

(defvar org-emphasis-plus-mode)

(defun org-emphasis-plus--set-and-refresh (symbol value)
  "Set custom SYMBOL to VALUE and refresh if `org-emphasis-plus-mode' is active."
  (set-default symbol value)
  (when (bound-and-true-p org-emphasis-plus-mode)
    (org-emphasis-plus--apply)
    (org-emphasis-plus--refresh-org-buffers)))

(defcustom org-emphasis-plus-extra-pre-chars
  org-emphasis-plus-default-cjk-chars
  "Extra characters allowed immediately before an opening emphasis marker.
The string is appended inside a regexp character alternative `[...]'.
Avoid placing an unescaped `]' or a leading `^' in this string."
  :type 'string
  :set #'org-emphasis-plus--set-and-refresh
  :group 'org-emphasis-plus)

(defcustom org-emphasis-plus-extra-post-chars
  org-emphasis-plus-default-cjk-chars
  "Extra characters allowed immediately after a closing emphasis marker.
The string is appended inside a regexp character alternative `[...]'.
Avoid placing an unescaped `]' or a leading `^' in this string."
  :type 'string
  :set #'org-emphasis-plus--set-and-refresh
  :group 'org-emphasis-plus)

(defcustom org-emphasis-plus-zwsp-skip-blocks t
  "When non-nil, U+200B cleanup skips src, example, verbatim, and export blocks."
  :type 'boolean
  :group 'org-emphasis-plus)

;;; Internal state

(defvar org-emphasis-plus--saved-components nil
  "Original `org-emphasis-regexp-components' saved before enabling the mode.")

(defvar org-emphasis-plus--parser-regexps nil
  "Alist mapping each emphasis marker string to `(OPENING-RE . CLOSING-RE)'.")

(defconst org-emphasis-plus--all-markers '("*" "/" "_" "+" "=" "~")
  "All Org emphasis marker strings.")

;;; Regexp construction

(defun org-emphasis-plus--build-components (base)
  "Return a copy of BASE emphasis components with extra CJK border chars."
  (let* ((pre (concat (nth 0 base) org-emphasis-plus-extra-pre-chars))
         (post (concat (nth 1 base) org-emphasis-plus-extra-post-chars))
         (border (nth 2 base))
         (body (nth 3 base))
         (nl (nth 4 base)))
    (list pre post border body nl)))

(defun org-emphasis-plus--build-parser-regexps (pre post)
  "Build cached `(OPENING-RE . CLOSING-RE)' alist for PRE and POST borders."
  (mapcar
   (lambda (mark)
     (let ((qmark (regexp-quote mark)))
       (cons mark
             (cons (format "\\(?:^\\|[%s]\\)%s[^[:space:]]" pre qmark)
                   (format "[^[:space:]]\\(%s\\)\\(?:[%s]\\|$\\)" qmark post)))))
   org-emphasis-plus--all-markers))

(defun org-emphasis-plus--apply ()
  "Apply extended emphasis boundaries and rebuild cached regexps."
  (let* ((base (or org-emphasis-plus--saved-components
                   org-emphasis-regexp-components))
         (erc (org-emphasis-plus--build-components base)))
    (org-set-emph-re 'org-emphasis-regexp-components erc)
    (setq org-emphasis-plus--parser-regexps
          (org-emphasis-plus--build-parser-regexps (nth 0 erc) (nth 1 erc)))))

(defun org-emphasis-plus--refresh-org-buffers ()
  "Reset Org element caches and flush font-lock in all live Org buffers."
  (dolist (buf (buffer-list))
    (when (buffer-live-p buf)
      (with-current-buffer buf
        (when (derived-mode-p 'org-mode)
          (when (fboundp 'org-element-cache-reset)
            (org-element-cache-reset))
          (when font-lock-mode
            (font-lock-flush)))))))

;;; Font-lock engine

(defun org-emphasis-plus--quick-re (excluded-markers)
  "Return quick-search regexp matching allowed markers not in EXCLUDED-MARKERS."
  (let ((allowed nil))
    (dolist (m org-emphasis-plus--all-markers)
      (unless (member m excluded-markers)
        (push m allowed)))
    (when allowed
      ;; None of *, /, _, +, =, ~ are range or negation operators inside `[...]'.
      (format "\\([%s]\\|^\\)\\([%s]\\)"
              (car org-emphasis-regexp-components)
              (mapconcat #'identity (nreverse allowed) "")))))

(defun org-emphasis-plus--fontify-region (limit excluded-markers)
  "Fontify one emphasis span up to LIMIT, ignoring EXCLUDED-MARKERS.
Moves point past the closing marker of the matched span so a closing marker
preceded by a CJK character is never re-entered as a new opening marker.
For non-verbatim spans, recursively fontifies nested emphasis inside the
span's content region."
  (let ((quick-re (org-emphasis-plus--quick-re excluded-markers)))
    (when quick-re
      (catch :exit
        (while (re-search-forward quick-re limit t)
          (let* ((marker (match-string 2))
                 (verbatim? (member marker '("~" "="))))
            (when (save-excursion
                    (goto-char (match-beginning 0))
                    (and
                     ;; Do not match table hlines.
                     (not (and (equal marker "+")
                               (org-match-line
                                "[ \t]*\\(|[-+]+|?\\|\\+[-+]+\\+\\)[ \t]*$")))
                     ;; Do not match headline stars.
                     (not (and (equal marker "*")
                               (save-excursion
                                 (forward-char)
                                 (skip-chars-backward "*")
                                 (looking-at-p org-outline-regexp-bol))))
                     ;; Match full emphasis markup regexp.
                     (looking-at (if verbatim? org-verbatim-re org-emph-re))
                     ;; Do not match past LIMIT.
                     (<= (match-end 2) limit)
                     ;; Do not span over paragraph boundaries.
                     (not (string-match-p org-element-paragraph-separate
                                          (match-string 2)))
                     ;; Do not span over cells in table rows.
                     (not (and (save-match-data (org-match-line "[ \t]*|"))
                               (string-match-p "|" (match-string 4))))))
              (let* ((entry (assoc marker org-emphasis-alist))
                     (face (nth 1 entry))
                     (m (if org-hide-emphasis-markers 4 2))
                     (m0-beg (match-beginning 0))
                     (m0-end (match-end 0))
                     (m2-beg (match-beginning 2))
                     (m2-end (match-end 2))
                     (m3-beg (match-beginning 3))
                     (m3-end (match-end 3))
                     (m4-beg (match-beginning 4))
                     (m4-end (match-end 4))
                     (m5-beg (match-beginning 5))
                     (face-beg (match-beginning m))
                     (face-end (match-end m)))
                (font-lock-prepend-text-property face-beg face-end 'face face)
                (when verbatim?
                  (org-remove-flyspell-overlays-in m0-beg m0-end)
                  (remove-text-properties
                   m2-beg m2-end '(display t invisible t intangible t)))
                (add-text-properties
                 m2-beg m2-end '(font-lock-multiline t org-emphasis t))
                (when (and org-hide-emphasis-markers
                           (not (org-at-comment-p)))
                  (add-text-properties m4-end m5-beg '(invisible t))
                  (when (fboundp 'org-rear-nonsticky-at)
                    (org-rear-nonsticky-at m5-beg))
                  (add-text-properties m3-beg m3-end '(invisible t)))
                ;; Recursively fontify nested emphasis inside non-verbatim spans.
                (when (and (not verbatim?)
                           (>= (- m4-end m4-beg) 3))
                  (let ((inner-excluded (cons marker excluded-markers)))
                    (save-excursion
                      (save-restriction
                        (narrow-to-region m4-beg m4-end)
                        (goto-char (point-min))
                        (while (and (< (point) (point-max))
                                    (org-emphasis-plus--fontify-region
                                     (point-max) inner-excluded)))))))
                ;; Advance past the closing marker (but before the trailing
                ;; post-border character) so consecutive spans separated by a
                ;; single character (e.g. `=甲=和=乙=') both match cleanly.
                (goto-char m2-end)
                (throw :exit t)))))))))

(defun org-emphasis-plus--do-emphasis-faces (limit)
  "Override for `org-do-emphasis-faces' up to LIMIT with CJK boundaries."
  (org-emphasis-plus--fontify-region limit nil))

;;; Org-element parser integration

(defun org-emphasis-plus--parse-generic-emphasis (mark type)
  "Override for `org-element--parse-generic-emphasis' with CJK boundaries.
MARK is the delimiter string used.  TYPE is a symbol among
`bold', `code', `italic', `strike-through', `underline', and `verbatim'."
  (save-excursion
    (let* ((origin (point))
           (pair (cdr (assoc mark org-emphasis-plus--parser-regexps)))
           (opening-re (car pair))
           (closing-re (cdr pair)))
      (when (and opening-re closing-re)
        (unless (bolp) (forward-char -1))
        (when (looking-at-p opening-re)
          (goto-char (1+ origin))
          (when (re-search-forward closing-re nil t)
            (let ((closing (match-end 1)))
              (goto-char closing)
              (let* ((post-blank (skip-chars-forward " \t"))
                     (contents-begin (1+ origin))
                     (contents-end (1- closing)))
                (org-element-create
                 type
                 (append
                  (list :begin origin
                        :end (point)
                        :post-blank post-blank)
                  (if (memq type '(code verbatim))
                      (list :value
                            (if (fboundp 'org-element-deferred-create)
                                (org-element-deferred-create
                                 t #'org-element--substring
                                 (- contents-begin origin)
                                 (- contents-end origin))
                              (buffer-substring-no-properties
                               contents-begin contents-end)))
                    (list :contents-begin contents-begin
                          :contents-end contents-end))))))))))))

;;; Zero-width space (U+200B) cleanup utilities

(defconst org-emphasis-plus--zwsp "\u200b"
  "Zero-width space character (U+200B).")

(defconst org-emphasis-plus--zwsp-adjacent-re
  (concat "\\(?:"
          org-emphasis-plus--zwsp "\\([*/_+=~]\\)"
          "\\|"
          "\\([*/_+=~]\\)" org-emphasis-plus--zwsp
          "\\)")
  "Regexp matching a U+200B immediately before or after an emphasis marker.")

(defun org-emphasis-plus--in-protected-block-p ()
  "Return non-nil if point is inside a src, example, verbatim, or export block."
  (and (derived-mode-p 'org-mode)
       (save-excursion
         (let ((case-fold-search t))
           (when (re-search-backward
                  "^[ \t]*#\\+\\(begin\\|end\\)_\\(src\\|example\\|export\\|verse\\)\\b"
                  nil t)
             (string-equal-ignore-case (match-string 1) "begin"))))))

;;;###autoload
(defun org-emphasis-plus-count-zwsp (&optional beg end)
  "Count zero-width space (U+200B) characters in region BEG..END or buffer.
Returns a cons cell `(TOTAL . ADJACENT)' where ADJACENT is the count of
U+200B characters directly next to Org emphasis markers."
  (interactive
   (if (use-region-p)
       (list (region-beginning) (region-end))
     (list (point-min) (point-max))))
  (let ((beg (or beg (point-min)))
        (end (or end (point-max)))
        (total 0)
        (adjacent 0))
    (save-excursion
      (goto-char beg)
      (while (search-forward org-emphasis-plus--zwsp end t)
        (unless (and org-emphasis-plus-zwsp-skip-blocks
                     (org-emphasis-plus--in-protected-block-p))
          (setq total (1+ total))
          (let ((before (char-before (1- (point))))
                (after (char-after)))
            (when (or (and before (memq before '(?* ?/ ?_ ?+ ?= ?~)))
                      (and after (memq after '(?* ?/ ?_ ?+ ?= ?~))))
              (setq adjacent (1+ adjacent)))))))
    (when (called-interactively-p 'interactive)
      (message "Found %d U+200B character(s) (%d adjacent to emphasis markers)"
               total adjacent))
    (cons total adjacent)))

;;;###autoload
(defun org-emphasis-plus-clean-zwsp-buffer (&optional all beg end)
  "Remove zero-width spaces (U+200B) in region BEG..END or current buffer.
By default, only removes U+200B characters immediately adjacent to Org
emphasis markers (`*', `/', `_', `+', `=', `~').  With prefix argument ALL,
removes all U+200B characters in the target range.
Respects `org-emphasis-plus-zwsp-skip-blocks'.
Returns the number of removed characters."
  (interactive
   (if (use-region-p)
       (list current-prefix-arg (region-beginning) (region-end))
     (list current-prefix-arg (point-min) (point-max))))
  (let ((beg (or beg (point-min)))
        (end (copy-marker (or end (point-max))))
        (removed 0))
    (unwind-protect
        (save-excursion
          (goto-char beg)
          (if all
              (while (search-forward org-emphasis-plus--zwsp end t)
                (unless (and org-emphasis-plus-zwsp-skip-blocks
                             (org-emphasis-plus--in-protected-block-p))
                  (delete-char -1)
                  (setq removed (1+ removed))))
            (while (re-search-forward org-emphasis-plus--zwsp-adjacent-re end t)
              (unless (and org-emphasis-plus-zwsp-skip-blocks
                           (org-emphasis-plus--in-protected-block-p))
                (let ((m1 (match-beginning 1))
                      (m2 (match-beginning 2)))
                  (if m1
                      ;; Pattern was U+200B followed by marker: delete U+200B
                      ;; and keep point before marker in case marker is also
                      ;; followed by another U+200B.
                      (progn
                        (delete-region (1- m1) m1)
                        (goto-char (1- m1)))
                    ;; Pattern was marker followed by U+200B.
                    (delete-region (1+ m2) (+ m2 2))
                    (goto-char (1+ m2)))
                  (setq removed (1+ removed)))))))
      (set-marker end nil))
    (when (called-interactively-p 'interactive)
      (message "Removed %d U+200B character(s)" removed))
    removed))

;;;###autoload
(defun org-emphasis-plus-clean-zwsp-directory (directory &optional all recursive)
  "Clean zero-width spaces (U+200B) in Org files under DIRECTORY.
By default only cleans U+200B adjacent to emphasis markers.  With prefix
argument ALL, cleans all U+200B characters.  When RECURSIVE is non-nil (default
when called interactively), searches subdirectories as well.
Only writes files that actually changed.  Returns `(FILES-CHANGED . REMOVED)'."
  (interactive
   (list (read-directory-name "Clean U+200B in Org files under: ")
         current-prefix-arg
         t))
  (let ((files (if recursive
                   (directory-files-recursively directory "\\.org\\'")
                 (directory-files directory t "\\.org\\'")))
        (files-changed 0)
        (total-removed 0))
    (dolist (file files)
      (when (file-regular-p file)
        (let ((existing (find-buffer-visiting file)))
          (if existing
              (with-current-buffer existing
                (let ((n (org-emphasis-plus-clean-zwsp-buffer all)))
                  (when (> n 0)
                    (save-buffer)
                    (setq files-changed (1+ files-changed)
                          total-removed (+ total-removed n)))))
            (with-temp-buffer
              (insert-file-contents file)
              (delay-mode-hooks (org-mode))
              (let ((n (org-emphasis-plus-clean-zwsp-buffer all)))
                (when (> n 0)
                  (write-region (point-min) (point-max) file nil 'silent)
                  (setq files-changed (1+ files-changed)
                        total-removed (+ total-removed n)))))))))
    (when (called-interactively-p 'interactive)
      (message "Cleaned %d U+200B character(s) across %d file(s)"
               total-removed files-changed))
    (cons files-changed total-removed)))

;;; Minor mode

;;;###autoload
(define-minor-mode org-emphasis-plus-mode
  "Global minor mode enabling space-free CJK emphasis in Org mode.

When enabled:
- Extends `org-emphasis-regexp-components' with CJK characters and Chinese
  punctuation so font-lock and `org-emphasize' work without spaces.
- Advises `org-do-emphasis-faces' to prevent closing markers from being
  re-parsed as opening markers and to support nested emphasis.
- Advises `org-element--parse-generic-emphasis' so Org export backends
  (HTML, LaTeX, Markdown, ox-hugo, etc.) and `org-element-context' match
  the same boundaries.

When disabled:
- Removes all advice so there is zero runtime overhead.
- Restores the original `org-emphasis-regexp-components' and refreshes
  Org caches and font-lock."
  :global t
  :group 'org-emphasis-plus
  (if org-emphasis-plus-mode
      (progn
        (unless org-emphasis-plus--saved-components
          (setq org-emphasis-plus--saved-components
                (copy-sequence org-emphasis-regexp-components)))
        (org-emphasis-plus--apply)
        (advice-add 'org-do-emphasis-faces
                    :override #'org-emphasis-plus--do-emphasis-faces)
        (advice-add 'org-element--parse-generic-emphasis
                    :override #'org-emphasis-plus--parse-generic-emphasis)
        (org-emphasis-plus--refresh-org-buffers))
    (advice-remove 'org-do-emphasis-faces
                   #'org-emphasis-plus--do-emphasis-faces)
    (advice-remove 'org-element--parse-generic-emphasis
                   #'org-emphasis-plus--parse-generic-emphasis)
    (when org-emphasis-plus--saved-components
      (org-set-emph-re 'org-emphasis-regexp-components
                       org-emphasis-plus--saved-components)
      (setq org-emphasis-plus--saved-components nil))
    (setq org-emphasis-plus--parser-regexps nil)
    (org-emphasis-plus--refresh-org-buffers)))

(provide 'org-emphasis-plus)
;;; org-emphasis-plus.el ends here

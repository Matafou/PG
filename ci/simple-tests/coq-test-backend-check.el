;;; coq-test-backend-check.el --- Test the check of coq-backend  -*- lexical-binding: t -*-
;;
;; This file is part of Proof General.
;;
;; License:     GPL (GNU GENERAL PUBLIC LICENSE)

;;; Commentary:
;;
;; Test `proof-custom-initialize-checked': a value set before the
;; `defcustom' that does not match its :type, like a typo in the value
;; of `coq-backend', is warned when the `defcustom' is evaluated.

;;; Code:

;; a typo, before loading coq-mode.el, which defines it
(defvar coq-backend)
(setq coq-backend 'pc)

(require 'proof-site)
(require 'ert)
(require 'cl-lib)
;; loaded now: when loaded by coq-mode.el, it would define
;; `display-warning' again, see `coq-test-backend-check-warnings'
(require 'warnings)

(defvar coq-test-backend-check-option)

(defmacro coq-test-backend-check-warnings (&rest body)
  "Run BODY, return the messages of the warnings it displays."
  (declare (indent 0) (debug t))
  `(let ((warnings nil))
     (cl-letf (((symbol-function 'display-warning)
                (lambda (_type message &rest _) (push message warnings))))
       ,@body)
     warnings))

(defun coq-test-backend-check-declare ()
  "Declare `coq-test-backend-check-option', checked, return the warnings."
  (coq-test-backend-check-warnings
    (custom-declare-variable
     'coq-test-backend-check-option ''a "An option for the tests."
     :type '(choice (const a) (const b)) :group 'proof-general
     :initialize #'proof-custom-initialize-checked)))

(ert-deftest coq-test-backend-check-option ()
  "A value set before the `defcustom' is checked, it is kept."
  (dolist (value '(b c))
    (makunbound 'coq-test-backend-check-option)
    (setq coq-test-backend-check-option value)
    (let ((warnings (coq-test-backend-check-declare)))
      (should (eq coq-test-backend-check-option value))
      (if (eq value 'b)
          (should-not warnings)
        (should (= (length warnings) 1))
        (should (string-match-p
                 "\\_<c\\_>.* of .coq-test-backend-check-option. does not match"
                 (car warnings))))))
  ;; not set: the standard value
  (makunbound 'coq-test-backend-check-option)
  (should-not (coq-test-backend-check-declare))
  (should (eq coq-test-backend-check-option 'a)))

(ert-deftest coq-test-backend-check-coq-backend ()
  "A typo in `coq-backend' is warned when the first Coq file is visited.
Coq mode has no backend."
  (let* ((file (make-temp-file "backend_check" nil ".v" "Definition x := 0.\n"))
         (buffer nil)
         (warnings (coq-test-backend-check-warnings
                     (setq buffer (find-file-noselect file)))))
    (unwind-protect
        (progn
          (should (= (length warnings) 1))
          (should (string-match-p "\\_<pc\\_>.* of .coq-backend. does not match"
                                  (car warnings)))
          (with-current-buffer buffer
            (should (eq major-mode 'coq-mode))
            (should-not (derived-mode-p 'proof-mode))))
      (kill-buffer buffer)
      (delete-file file))))

(provide 'coq-test-backend-check)

;;; coq-test-backend-check.el ends here

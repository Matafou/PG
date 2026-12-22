;;; coq-eglot-test-compile.el --- Tests of the Eglot backend: the compilation of the libraries  -*- lexical-binding: t -*-
;;
;; This file is part of Proof General.
;;
;; License:     GPL (GNU GENERAL PUBLIC LICENSE)

;;; Commentary:
;;
;; Test the compilation of the required libraries, with the Eglot backend.
;; See coq-eglot-test-common.el for the settings and the utilities.

;;; Code:

(require 'coq-eglot-test-common
         (expand-file-name "coq-eglot-test-common"
                           (file-name-directory
                            (or load-file-name buffer-file-name))))

;;; compilation of the required libraries

(defun clean-compiled ()
  "Delete the files produced by the compilation in `compile-directory'."
  (dolist (file (directory-files
                 compile-directory t "\\.\\(vo[sk]?\\|glob\\|aux\\)\\'"))
    (delete-file file)))

(defun compiled-p (library)
  "Non-nil if LIBRARY of `compile-directory' is compiled."
  (file-exists-p (expand-file-name (concat library ".vo") compile-directory)))

(defmacro with-compile-file (&rest body)
  "Run BODY visiting compile/eglot_compile.v, nothing compiled before.
The compilation before Require is on.  The server forgets the
libraries loaded by the previous tests."
  (declare (indent 0) (debug t))
  `(let ((coq-compile-before-require t))
     (clean-compiled)
     (unwind-protect
         (with-file (expand-file-name "eglot_compile.v" compile-directory)
           (coq-eglot-lsp-workspace-update)
           ,@body)
       (clean-compiled))))

(ert-deftest coq-eglot-compile-project-root ()
  "The server of a file runs in the directory of its _CoqProject."
  (skip-unless-server)
  (let ((project (coq-eglot-lsp-project compile-directory)))
    (should (eq (car project) 'transient))
    (should (file-equal-p (cdr project) compile-directory)))
  (should-not (coq-eglot-lsp-project default-directory)))

(ert-deftest coq-eglot-compile-before-require ()
  "Required libraries are compiled before the server checks the Require."
  (with-compile-file
    (goto-marker "def")
    (run #'coq-eglot-goto-point)
    (should (position-at-marker-p "def"))
    (should (equal (buffer-text "*response*") "a is defined"))
    (should (compiled-p "eglot_compile_b"))
    (should (compiled-p "eglot_compile_c"))
    (should-not (compiled-p "eglot_compile_bad"))
    ;; the compiler is the one of the Rocq of the buffer
    (should (equal (file-name-directory (coq--compiler))
                   (file-name-directory (coq-eglot-lsp-rocq))))))

(ert-deftest coq-eglot-no-implicit-root-load-path ()
  "Without project file, the server does not recursively bind its root,
unless the directory of the file is bound, see `coq-eglot-bind-directory'."
  (skip-unless-server)
  (let* ((dir (file-name-as-directory (make-temp-file "coq-eglot-" t)))
         (coq-eglot-bind-directory nil)
         (buffer nil))
    (unwind-protect
        (progn
          (with-temp-file (expand-file-name "x.v" dir)
            (insert "Definition one := 1.\n"))
          (setq buffer (find-file-noselect (expand-file-name "x.v" dir)))
          (with-current-buffer buffer
            (should-not (member (concat (directory-file-name dir) ",")
                                (cdr (coq-eglot-lsp--contact
                                      nil (project-current)))))))
      (when (buffer-live-p buffer)
        (with-current-buffer buffer (set-buffer-modified-p nil))
        (kill-buffer buffer))
      (delete-directory dir t))))

(defconst load-path-directory (expand-file-name "loadpath/")
  "Directory of the tests of the load path, without project file.
Its .dir-locals.el sets `coq-load-path'.")

(defun clean-load-path-library ()
  "Delete the files produced by the compilation of loadpath/lib."
  (dolist (file (directory-files
                 (expand-file-name "lib" load-path-directory) t
                 "\\.\\(vo[sk]?\\|glob\\|aux\\)\\'"))
    (delete-file file)))

(ert-deftest coq-eglot-load-path ()
  "The server gets the load path of the buffer, here from .dir-locals.el,
like the compilation."
  (skip-unless-server)
  (let ((coq-compile-before-require t)
        (enable-local-variables :all))
    (clean-load-path-library)
    (unwind-protect
        (with-file (expand-file-name "eglot_load_path.v" load-path-directory)
          (should (equal coq-load-path '((rec "lib" "LoadPathLib"))))
          (should (equal (coq-eglot-lsp-load-path-args)
                         (list "-R" (concat load-path-directory
                                            "lib,LoadPathLib"))))
          ;; without project file, the server may be the one of the
          ;; other tests, in the same version control repository
          (coq-eglot-exit)
          (goto-marker "check")
          (run #'coq-eglot-goto-point)
          (should (position-at-marker-p "check"))
          (should (string-match-p "\\`eglot_lib\\.x\\s-+: nat"
                                  (buffer-text "*response*")))
          ;; another load path than the one of the server: a warning
          (let ((coq-load-path nil) warned)
            (cl-letf (((symbol-function 'display-warning)
                       (lambda (&rest args) (setq warned args))))
              (coq-eglot-lsp-check-load-path))
            (should (string-match-p "another load path" (nth 1 warned))))
          (coq-eglot-exit))
      (clean-load-path-library))))

(ert-deftest coq-eglot-load-path-no-guessed-root ()
  "Only the explicit load path of the buffer is passed to the server."
  (let ((enable-local-variables :all)
        ;; not the directory of the buffer
        (project-dir (file-name-directory
                      (directory-file-name load-path-directory))))
    (with-file (expand-file-name "eglot_load_path.v" load-path-directory)
      (cl-letf (((symbol-function 'eglot--current-project)
                 (lambda () (cons 'transient project-dir))))
        (let ((args (cdr (coq-eglot-lsp--contact nil))))
          (should-not
           (member (directory-file-name project-dir)
                   (mapcar (lambda (arg) (string-remove-suffix "," arg)) args)))
          (should (member (concat load-path-directory "lib,LoadPathLib")
                          args)))))))

(ert-deftest coq-eglot-use-project-file-nil ()
  "Without `coq-use-project-file', the project of a file is its
directory in its repository, or else the file: its server does not run
in the directory of the dominating project file."
  (skip-unless-server)
  (let* ((coq-use-project-file nil)
         (dir (expand-file-name "lib/" load-path-directory))
         (file (expand-file-name "eglot_lib.v" dir))
         ;; the repository of the tests, if any
         (repository (coq-project-root dir)))
    (should-not (equal repository load-path-directory))
    (with-current-buffer (find-file-noselect file)
      (unwind-protect
          (progn
            (should (equal (coq-eglot-lsp-project dir)
                           (if repository
                               (list 'coq-eglot-dir dir repository)
                             (list 'coq-eglot-file file dir))))
            (should (equal (project-root (coq-eglot-lsp-project dir)) dir)))
        (kill-buffer)))))

(defmacro with-directory (files &rest body)
  "Run BODY with a temporary directory of FILES, deleted afterwards.
FILES is a list of (NAME . TEXT).  The directory is bound to `dir'.
Outside of any repository and project file."
  (declare (indent 1) (debug t))
  `(let ((dir (file-name-as-directory
               (make-temp-file "coq-eglot-dir-" t))))
     (unwind-protect
         (progn
           (pcase-dolist (`(,name . ,text) ,files)
             (let ((file (expand-file-name name dir)))
               (make-directory (file-name-directory file) t)
               (with-temp-file file (insert text))))
           ,@body)
       (delete-directory dir t))))

(defun bound-directory (dir file)
  "`coq-load-path' set by `coq-eglot-lsp--bind-directory' for FILE in DIR.
And the messages."
  (let ((messages nil))
    (with-temp-buffer
      (setq buffer-file-name (expand-file-name file dir))
      (setq default-directory dir)
      (cl-letf (((symbol-function 'message)
                 (lambda (format &rest args)
                   (push (apply #'format-message format args) messages))))
        (coq-eglot-lsp--bind-directory))
      (setq buffer-file-name nil)
      (list coq-load-path messages))))

(ert-deftest coq-eglot-bind-directory ()
  "Without project file nor load path, the directory of the file is
bound, with a message.  Not with a project file, even unused, nor with
a load path, nor in the home directory, nor if disabled."
  (with-directory '(("a.v" . "") ("p/_CoqProject" . "") ("p/b.v" . ""))
    (pcase-let ((`(,load-path ,messages) (bound-directory dir "a.v")))
      (should (equal load-path (list dir)))
      (should (string-match-p "_CoqProject" (car messages))))
    (let ((dir (expand-file-name "p/" dir)))
      (should-not (car (bound-directory dir "b.v")))
      (let ((coq-use-project-file nil))
        (should-not (car (bound-directory dir "b.v")))))
    (let ((coq-load-path '(("lib" "Lib"))))
      (should (equal (car (bound-directory dir "a.v")) '(("lib" "Lib")))))
    (let ((coq-eglot-bind-directory nil))
      (should-not (car (bound-directory dir "a.v"))))
    (let ((process-environment (cons (concat "HOME=" dir)
                                     process-environment)))
      (should-not (car (bound-directory dir "a.v"))))))

(ert-deftest coq-eglot-bind-directory-require ()
  "A file without project file nor load path requires another file of
its directory, compiled before."
  (skip-unless-server)
  (let ((coq-compile-before-require t))
    (with-directory '(("m.v" . "Definition m := 42.\n")
                      ("w.v" . "Require Import m.\nCheck m. (* marker check *)\n"))
      (with-file (expand-file-name "w.v" dir)
        (should (equal coq-load-path (list dir)))
        (goto-marker "check")
        (run #'coq-eglot-goto-point)
        (should (position-at-marker-p "check"))
        (should (file-exists-p (expand-file-name "m.vo" dir)))
        (should (string-match-p "\\`m\\s-+: nat" (buffer-text "*response*")))
        (coq-eglot-exit)))))

(ert-deftest coq-eglot-repository-directories ()
  "In a repository without project file, the files of a directory share
a server, started there; the Rocq is the one of the repository."
  (skip-unless (executable-find "git"))
  (with-directory '(("a/x.v" . "") ("b/y.v" . ""))
    (should (eq 0 (call-process "git" nil nil nil "init" "-q" dir)))
    (let ((projects
           (mapcar (lambda (sub)
                     (with-temp-buffer
                       (setq default-directory (expand-file-name sub dir))
                       (coq-eglot-lsp-project-id)))
                   '("a/" "b/"))))
      (should (equal projects
                     (list (list 'coq-eglot-dir (expand-file-name "a/" dir) dir)
                           (list 'coq-eglot-dir (expand-file-name "b/" dir) dir))))
      (should (equal (project-root (car projects)) (expand-file-name "a/" dir)))
      (should (equal (mapcar #'coq-eglot-lsp--common-project projects)
                     (list dir dir))))))

(ert-deftest coq-eglot-bind-directory-suggests-project-file ()
  "In a repository, the message of the bound directory suggests creating
a project file at the root of the repository."
  (skip-unless (executable-find "git"))
  (with-directory '(("a/x.v" . ""))
    (let ((sub (expand-file-name "a/" dir)))
      (should-not (string-match-p "coq-create-project-file"
                                  (car (nth 1 (bound-directory sub "x.v")))))
      (should (eq 0 (call-process "git" nil nil nil "init" "-q" dir)))
      (let ((message (car (nth 1 (bound-directory sub "x.v")))))
        (should (string-match-p "coq-create-project-file" message))
        (should (string-match-p (regexp-quote (abbreviate-file-name dir))
                                message))))))

(ert-deftest coq-eglot-project-file-created ()
  "A project file created in a repository replaces the bound directory:
the server of the directory stops, the next command starts the one of
the project, at its root, with the load path of the project file."
  (skip-unless (executable-find "git"))
  (with-directory '(("a/x.v" . "Definition x := 1. (* marker def *)\n"))
    (should (eq 0 (call-process "git" nil nil nil "init" "-q" dir)))
    (with-file (expand-file-name "a/x.v" dir)
      (should (equal coq-load-path (list (expand-file-name "a/" dir))))
      (goto-marker "def")
      (run #'coq-eglot-goto-point)
      (should (position-at-marker-p "def"))
      (should (equal (project-root
                      (eglot--project (coq-eglot-lsp-current-server)))
                     (expand-file-name "a/" dir)))
      (cl-letf (((symbol-function 'read-string) (lambda (&rest _) "Foo")))
        (coq-create-project-file))
      (should (file-exists-p (expand-file-name "_CoqProject" dir)))
      (should (equal coq-load-path
                     (list (list 'rec (directory-file-name dir) "Foo"))))
      (should-not (coq-eglot-lsp-current-server))
      (should (= (coq-eglot-position) (point-min)))
      (goto-marker "def")
      (run #'coq-eglot-goto-point)
      (should (position-at-marker-p "def"))
      (should (equal (project-root
                      (eglot--project (coq-eglot-lsp-current-server)))
                     dir))
      (coq-eglot-exit))))

(ert-deftest coq-eglot-refused-compiled-file ()
  "An error of Rocq refusing a compiled file suggests cleaning."
  (with-test-file
    (let ((said nil))
      (cl-letf (((symbol-function 'message)
                 (lambda (format &rest args)
                   (setq said (apply #'format-message format args)))))
        (coq-eglot--show-error "The file /tmp/a.vo contains library a \
and not library Foo.a.")
        (should (string-match-p "coq-clean-compiled-files" said))
        (setq said nil)
        (coq-eglot--show-error "The reference foo was not found.")
        (should-not said)))))

;;; Environment of the buffer

(defun wrap-programs (bin real log)
  "Put in BIN scripts for the programs of Rocq in REAL that log and run them.
Each appends a line \"NAME env=$COQ_TEST_ENV args=ARGS\" to LOG, then
runs the program NAME of the directory REAL."
  (dolist (name '("rocq" "coqtop" "coqc" "coqdep" "coq-lsp" "rocq-lsp"
                  "ocamlc"))
    (let ((program (expand-file-name name real)))
      (when (file-executable-p program)
        (let ((file (expand-file-name name bin)))
          (with-temp-file file
            (insert (format "#!/bin/sh\necho \"%s env=$COQ_TEST_ENV \
args=$*\" >> '%s'\nexec '%s' \"$@\"\n"
                            name log program)))
          (set-file-modes file #o755))))))

(ert-deftest coq-eglot-buffer-environment ()
  "The server and the compilation run with the `exec-path' and
`process-environment' of the buffer, set buffer locally after its major
mode, like envrc does: Eglot connects after the command that opened the
file, from its buffer."
  (skip-unless-server)
  (let ((real (file-name-directory
               (file-truename (car (coq-eglot-lsp-server-command))))))
    (with-directory '(("_CoqProject" . "-R . P\n")
                      ("a.v" . "Definition x := 0.\n")
                      ("b.v" . "Require Import P.a.\nCheck x. (* marker end *)\n"))
      (let* ((bin (expand-file-name "bin/" dir))
             (log (expand-file-name "log" dir))
             (envrc (lambda ()
                      (when (and buffer-file-name
                                 (file-in-directory-p buffer-file-name dir))
                        (setq-local exec-path
                                    (cons bin (default-value 'exec-path)))
                        (setq-local process-environment
                                    (cons "COQ_TEST_ENV=a"
                                          (default-value
                                           'process-environment))))))
             (coq-compile-before-require t))
        (make-directory bin)
        (wrap-programs bin real log)
        (should-not (member bin exec-path))
        (add-hook 'after-change-major-mode-hook envrc)
        (unwind-protect
            (without-user-rocq
              (with-file (expand-file-name "b.v" dir)
                (should (equal (car exec-path) bin))
                (goto-marker "end")
                (run #'coq-eglot-goto-point)
                (should (position-at-marker-p "end"))
                (should (string-prefix-p
                         bin (car (process-command
                                   (jsonrpc--process
                                    (coq-eglot-lsp-current-server))))))
                (coq-eglot-exit)))
          (remove-hook 'after-change-major-mode-hook envrc))
        (should (file-exists-p (expand-file-name "a.vo" dir)))
        (let ((lines (with-temp-buffer
                       (insert-file-contents log)
                       (split-string (buffer-string) "\n" t))))
          ;; the server ran, the compilation of a.v too
          (should (seq-find (lambda (line)
                              (and (string-match-p "lsp env=" line)
                                   (not (string-match-p "--version" line))))
                            lines))
          (should (seq-find (lambda (line) (string-match-p "/a\\.v" line))
                            lines))
          (dolist (line lines)
            (should (string-match-p " env=a " line))))))))

(ert-deftest coq-eglot-compile-vo-no-locks ()
  "The compilation produces .vo files and locks nothing, whatever the
options of Proof General, set again globally before each compilation:
the server loads the .vo files only, the locks are for the proof shell
of Proof General."
  (let ((coq-compile-vos 'vos)
        (coq-lock-ancestors t))
    (with-compile-file
      (goto-marker "def")
      (run #'coq-eglot-goto-point)
      (should (position-at-marker-p "def"))
      (should (compiled-p "eglot_compile_b"))
      (should (compiled-p "eglot_compile_c"))
      (should (eq coq-compile-vos 'ensure-vo))
      (should-not coq-lock-ancestors))))

(ert-deftest coq-eglot-compile-next ()
  "A Require processed alone is compiled first too.
The file starts with a sentence, not a comment."
  (with-compile-file
    (run #'coq-eglot-assert-next-command)
    (should-not (compiled-p "eglot_compile_b"))
    (run #'coq-eglot-assert-next-command)
    (should (position-at-marker-p "require"))
    (should (compiled-p "eglot_compile_b"))))

(ert-deftest coq-eglot-compile-failure ()
  "A failed compilation stops the proof position before its Require.
The sentences before it are checked."
  (with-compile-file
    (run #'coq-eglot-process-buffer)
    (should (position-at-marker-p "def"))
    (should (string-match-p "Compilation of the required libraries failed"
                            (buffer-text "*response*")))
    (should (string-match-p "undefined_identifier"
                            (buffer-text coq--compile-response-buffer)))
    (should (string-prefix-p "From EglotCompile Require eglot_compile_bad."
                             (error-overlay-text 'coq-error-sentence-face)))
    ;; nothing is compiled when the Require is the next sentence
    (run #'coq-eglot-assert-next-command)
    (should (position-at-marker-p "def"))
    (should (string-match-p "Compilation of the required libraries failed"
                            (buffer-text "*response*")))))

(ert-deftest coq-eglot-compile-off ()
  "Nothing is compiled if `coq-compile-before-require' is nil."
  (with-compile-file
    (let ((coq-compile-before-require nil))
      (goto-marker "def")
      (run #'coq-eglot-goto-point)
      (should (position-at-marker-p "before"))
      (should-not (compiled-p "eglot_compile_b")))))

(ert-deftest coq-eglot-compile-interrupt ()
  "Interrupting kills the compilation, the proof position stays."
  (with-compile-file
    (goto-marker "def")
    (coq-eglot-goto-point)
    (should (coq-eglot-compile-running-p))
    (coq-eglot-interrupt)
    (should-not (coq-eglot-checking-p))
    (should-not (coq-eglot-compile-running-p))
    (should-not (cl-some (lambda (p) (process-get p 'coq-compilation-job))
                         (process-list)))
    (accept-process-output nil 0.3)
    (should (= (coq-eglot-position) (point-min)))))

(ert-deftest coq-eglot-compile-changed-library ()
  "A library changed after it was loaded is recompiled and reloaded."
  (let ((source (expand-file-name "eglot_compile_c.v" compile-directory)))
    (with-compile-file
      (unwind-protect
          (progn
            (goto-marker "def")
            (run #'coq-eglot-goto-point)
            (should (equal (query #'coq-eglot-query "Compute a")
                           "= 42\n     : nat"))
            (run #'coq-eglot-retract-buffer)
            (with-temp-file source (insert "Definition c := 1.\n"))
            (goto-marker "def")
            (run #'coq-eglot-goto-point)
            (should (position-at-marker-p "def"))
            (should (equal (query #'coq-eglot-query "Compute a")
                           "= 2\n     : nat")))
        (with-temp-file source (insert "Definition c := 41.\n"))))))

(defun outdated-require ()
  "Text of the processed Require sentence marked as outdated, or nil."
  (cl-loop for ov in coq-eglot-compile--loaded
           when (eq (overlay-get ov 'face) 'coq-eglot-outdated-require)
           return (buffer-substring (overlay-start ov) (overlay-end ov))))

(ert-deftest coq-eglot-compile-outdated ()
  "A processed Require loading a library changed since is marked.
Until the user goes back before it."
  (let* ((source (expand-file-name "eglot_compile_c.v" compile-directory))
         (contents (with-temp-buffer
                     (insert-file-contents source) (buffer-string)))
         library)
    (with-compile-file
      (unwind-protect
          (let ((script (current-buffer)))
            (goto-marker "def")
            (run #'coq-eglot-goto-point)
            (should-not (outdated-require))
            (should (equal (coq-eglot--lighter) " Coq-LSP"))
            ;; an indirect dependency is edited in a buffer
            (setq library (find-file-noselect source))
            (with-current-buffer library
              (goto-char (point-max))
              (insert "(* edited *)\n"))
            (accept-process-output nil 0.1)
            (should (equal (outdated-require)
                           "From EglotCompile Require eglot_compile_b."))
            (should (string-match-p "eglot_compile_c\\.v"
                                    (get-char-property
                                     (save-excursion (goto-marker "require")
                                                     (line-beginning-position))
                                     'help-echo)))
            (should (equal (coq-eglot--lighter) " Coq-LSP!"))
            ;; undone by reverting
            (with-current-buffer library (revert-buffer t t))
            (should-not (outdated-require))
            ;; saved: the source is newer than the loaded library
            (with-current-buffer library
              (goto-char (point-max))
              (insert "(* edited *)\n")
              (let ((inhibit-message t)) (save-buffer)))
            (accept-process-output nil 0.1)
            (with-current-buffer script
              (should (outdated-require))
              ;; the proof position does not move
              (should (position-at-marker-p "def"))
              ;; going back before the Require removes the mark
              (goto-marker "before")
              (run #'coq-eglot-goto-point)
              (should-not (outdated-require))
              (should (equal (coq-eglot--lighter) " Coq-LSP"))
              ;; processing it again compiles the new version
              (goto-marker "def")
              (run #'coq-eglot-goto-point)
              (should (position-at-marker-p "def"))
              (should-not (outdated-require))))
        (when (buffer-live-p library)
          (with-current-buffer library (set-buffer-modified-p nil))
          (kill-buffer library))
        (with-temp-file source (insert contents))))))

(ert-deftest coq-eglot-compile-shared-library ()
  "Two scripts loading the same library are both marked when it changes.
When one of them loads the new version, the other stays marked."
  (let* ((source (expand-file-name "eglot_compile_c.v" compile-directory))
         (contents (with-temp-buffer
                     (insert-file-contents source) (buffer-string)))
         library)
    (with-compile-file
      (unwind-protect
          (let ((script (current-buffer)))
            (goto-marker "def")
            (run #'coq-eglot-goto-point)
            (with-file (expand-file-name "eglot_compile2.v" compile-directory)
              (goto-marker "def")
              (run #'coq-eglot-goto-point)
              (should (position-at-marker-p "def"))
              (should-not (outdated-require))
              ;; the shared library changes
              (setq library (find-file-noselect source))
              (with-current-buffer library
                (goto-char (point-max))
                (insert "(* edited *)\n")
                (let ((inhibit-message t)) (save-buffer)))
              (should (outdated-require))
              (with-current-buffer script (should (outdated-require)))
              ;; the second script loads the new version
              (goto-marker "before")
              (run #'coq-eglot-goto-point)
              (goto-marker "def")
              (run #'coq-eglot-goto-point)
              (should (position-at-marker-p "def"))
              (should-not (outdated-require))
              (with-current-buffer script
                (should (outdated-require))
                (should (position-at-marker-p "def")))))
        (when (buffer-live-p library)
          (with-current-buffer library (set-buffer-modified-p nil))
          (kill-buffer library))
        (with-temp-file source (insert contents))))))

;;; coq-eglot-test-compile.el ends here

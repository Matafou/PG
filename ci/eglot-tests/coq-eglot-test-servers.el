;;; coq-eglot-test-servers.el --- Tests of the Eglot backend: the Rocq of a project  -*- lexical-binding: t -*-
;;
;; This file is part of Proof General.
;;
;; License:     GPL (GNU GENERAL PUBLIC LICENSE)

;;; Commentary:
;;
;; Test the choice of the Rocq checking a project, and the servers of
;; twins in the same project, with the Eglot backend.
;; See coq-eglot-test-common.el for the settings and the utilities.

;;; Code:

(require 'coq-eglot-test-common
         (expand-file-name "coq-eglot-test-common"
                           (file-name-directory
                            (or load-file-name buffer-file-name))))
(require 'coq-eglot-servers)
(require 'coq-eglot-twin)

;;; Without server

(defmacro with-project (files &rest body)
  "Run BODY in a temporary project with a _CoqProject and FILES.
FILES is a list of (NAME . TEXT).  The directory is bound to `dir', its
files are visited by `visit'.  Their buffers and servers are killed
afterwards, the choices of Rocq for the project are forgotten."
  (declare (indent 1) (debug t))
  `(let* ((dir (file-name-as-directory (make-temp-file "coq-eglot-project-" t)))
          (proof-three-window-enable nil))
     (with-temp-file (expand-file-name "_CoqProject" dir)
       (insert "-R . Proj\n"))
     (pcase-dolist (`(,name . ,text) ,files)
       (let ((file (expand-file-name name dir)))
         (make-directory (file-name-directory file) t)
         (with-temp-file file (insert text))))
     (unwind-protect
         (cl-flet ((visit (name)
                     (find-file-noselect (expand-file-name name dir))))
           ,@body)
       (coq-eglot-lsp-set-project-rocq (cons 'transient dir) nil)
       (dolist (buffer (buffer-list))
         (when (and (buffer-file-name buffer)
                    (string-prefix-p dir (buffer-file-name buffer)))
           (with-current-buffer buffer
             (when coq-eglot--twin (coq-eglot-twin-unpair))
             (ignore-errors (coq-eglot-lsp-shutdown))
             (set-buffer-modified-p nil))
           (kill-buffer buffer)))
       (delete-directory dir t)
       (delete-other-windows))))

(ert-deftest coq-eglot-servers-own-project ()
  "A buffer with a server of its own has a project of its own, with the
root of the project shared by the other files."
  (with-project '(("a.v" . "Definition a := 0.\n"))
    (with-current-buffer (visit "a.v")
      (should (equal (eglot--current-project) (cons 'transient dir)))
      (should (equal (coq-eglot-lsp-project-root) dir))
      (setq coq-eglot-lsp-own-rocq "sh")
      (unwind-protect
          (progn
            (should (equal (eglot--current-project)
                           (list 'coq-eglot-own (cons 'transient dir)
                                 (buffer-file-name))))
            (should (equal (project-root (eglot--current-project)) dir))
            (should (equal (coq-eglot-lsp-project-root) dir)))
        (setq coq-eglot-lsp-own-rocq nil)))))

(ert-deftest coq-eglot-servers-isolated-files ()
  "Without project file, each file is a project of its own, in its
directory.  Also with `coq-use-project-file' nil."
  (let ((dir (file-name-as-directory (make-temp-file "coq-eglot-isolated-" t)))
        (buffers nil))
    (unwind-protect
        (progn
          (dolist (name '("a.v" "b.v"))
            (with-temp-file (expand-file-name name dir)
              (insert "Definition x := 0.\n"))
            (push (find-file-noselect (expand-file-name name dir)) buffers))
          (let ((projects (mapcar (lambda (buffer)
                                    (with-current-buffer buffer
                                      (should (equal (coq-eglot-lsp-project-root)
                                                     dir))
                                      (eglot--current-project)))
                                  buffers)))
            (should-not (equal (car projects) (cadr projects)))
            (should (equal (car projects)
                           (list 'coq-eglot-file
                                 (buffer-file-name (car buffers)) dir)))
            (should (equal (with-current-buffer (car buffers)
                             (coq-eglot-lsp-project-name))
                           "b.v"))))
      (dolist (buffer buffers) (kill-buffer buffer))
      (delete-directory dir t)))
  (with-project '(("a.v" . "Definition a := 0.\n"))
    (with-current-buffer (visit "a.v")
      (let ((coq-use-project-file nil))
        (should (eq (car (coq-eglot-lsp-project-id)) 'coq-eglot-file))))))

(ert-deftest coq-eglot-servers-fixed-at-first-start ()
  "The Rocq of a project follows `exec-path' until its first server
starts, then it is fixed for the session: like an opam switch selected
after visiting the file, and not after."
  (skip-unless-server)
  (with-project '(("a.v" . "Definition a := 0.\n"))
    (with-current-buffer (visit "a.v")
      (let ((rocq (coq-eglot-lsp-rocq)))
        (should-not (coq-eglot-lsp-project-rocq))
        ;; another switch before the start: not found
        (without-user-rocq
          (let ((exec-path nil))
            (should-error (coq-eglot-lsp-rocq) :type 'user-error)))
        (coq-eglot-lsp-connect)
        (should (wait-until #'coq-eglot-lsp-current-server 10))
        (should (equal (coq-eglot-lsp-project-rocq) rocq))
        ;; another switch after the start: the same Rocq
        (without-user-rocq
          (let ((exec-path nil))
            (should (equal (coq-eglot-lsp-rocq) rocq))))))))

(ert-deftest coq-eglot-servers-compile-version ()
  "The compilation uses the programs and the version of the Rocq of the
project, not those of `exec-path'."
  (skip-unless-server)
  (with-project '(("a.v" . "Definition a := 0.\n"))
    (with-current-buffer (visit "a.v")
      (let ((rocq (other-rocq)))
        (skip-unless rocq)
        (coq-eglot-lsp-set-project-rocq (coq-eglot-lsp-project-id) rocq)
        (coq-eglot-compile--set-programs)
        (should (equal proof-prog-name rocq))
        (should (equal (file-name-directory (coq--compiler))
                       (file-name-directory rocq)))
        (should (equal (file-name-directory (coq--dependency-analyzer))
                       (file-name-directory rocq)))
        (should (local-variable-p 'coq-autodetected-version))
        (should (equal (coq-version) (coq-prog-version rocq)))
        ;; set again for another Rocq
        (coq-eglot-lsp-set-project-rocq (coq-eglot-lsp-project-id) nil)
        (coq-eglot-compile--set-programs)
        (should (equal (file-name-directory (coq--compiler))
                       (file-name-directory (coq-eglot-lsp-rocq))))
        ;; a compiler set by the user takes precedence and is kept
        (setq-local coq-compiler "/my/coqc")
        (coq-eglot-lsp-set-project-rocq (coq-eglot-lsp-project-id) rocq)
        (coq-eglot-compile--set-programs)
        (should (equal coq-compiler "/my/coqc"))
        (should (equal (coq--compiler) "/my/coqc"))
        (should (equal (file-name-directory (coq--dependency-analyzer))
                       (file-name-directory rocq)))))))

(ert-deftest coq-eglot-servers-rocq-precedence ()
  "The Rocq of the buffer alone, then the one chosen for the project,
then the one of `coq-prog-name' set by the user, then the one of
`exec-path'."
  (with-project '(("a.v" . "Definition a := 0.\n"))
    (with-current-buffer (visit "a.v")
      (let ((sh (executable-find "sh"))
            (cat (executable-find "cat"))
            (ls (executable-find "ls")))
        (with-installation '("rocq")
          (let ((exec-path (list bin))
                (found (expand-file-name "rocq" bin)))
            (without-user-rocq
              (should (equal (coq-eglot-lsp-rocq) found))
              (setq-local coq-prog-name cat)
              (unwind-protect
                  (progn
                    (should (equal (coq-eglot-lsp-rocq) cat))
                    (coq-eglot-lsp-set-project-rocq (cons 'transient dir) sh)
                    (should (equal (coq-eglot-lsp-rocq) sh))
                    (should (equal (coq-eglot-lsp-default-rocq) sh))
                    (setq coq-eglot-lsp-own-rocq ls)
                    (unwind-protect
                        (progn
                          (should (equal (coq-eglot-lsp-rocq) ls))
                          (should (equal (coq-eglot-lsp-default-rocq) sh))
                          (should (coq-eglot-lsp-foreign-p)))
                      (setq coq-eglot-lsp-own-rocq nil))
                    (should-not (coq-eglot-lsp-foreign-p)))
                (kill-local-variable 'coq-prog-name)))))))))

(ert-deftest coq-eglot-servers-common-choice ()
  "The Rocq chosen for a project is common to the backends: the project
of a buffer is the one of `coq-project-id' for Proof General."
  (with-project '(("a.v" . "Definition a := 0.\n")
                  ("sub/b.v" . "Definition b := 0.\n"))
    (let ((sh (executable-find "sh"))
          (cat (executable-find "cat")))
      (with-current-buffer (visit "sub/b.v")
        (should (equal (coq-eglot-lsp--common-project (coq-eglot-lsp-project-id))
                       (coq-project-id)))
        (should (equal (coq-eglot-lsp-project-name) (abbreviate-file-name dir)))
        ;; chosen with Eglot: Proof General follows
        (coq-eglot-lsp-set-project-rocq (coq-eglot-lsp-project-id) sh)
        (should (equal (coq-project-prog) sh))
        (should (equal (coq-prog-of-project) sh)))
      (with-current-buffer (visit "a.v")
        ;; chosen with Proof General: Eglot follows
        (coq-set-project-prog (coq-project-id) cat)
        (should (equal (coq-eglot-lsp-rocq) cat)))))
  ;; an isolated file
  (let ((file (make-temp-file "coq-eglot-isolated-" nil ".v")))
    (unwind-protect
        (with-current-buffer (find-file-noselect file)
          (unwind-protect
              (should (equal (coq-eglot-lsp--common-project
                              (coq-eglot-lsp-project-id))
                             (coq-project-id)))
            (kill-buffer)))
      (delete-file file))))

(ert-deftest coq-eglot-servers-same-rocq ()
  "The same executable through other names is the same Rocq."
  (let ((sh (file-truename (executable-find "sh"))))
    (should (coq-prog-same-p "sh" sh))
    (should-not (coq-prog-same-p "sh" "cat"))
    ;; a Rocq not found
    (should-not (coq-prog-same-p "sh" nil))
    (should-not (coq-prog-same-p nil "sh"))))

(defun rocq-menu-item (rocq)
  "The menu item choosing the Rocq program ROCQ, designated alone."
  (let ((coq-prog--designated (list rocq)))
    (car (coq-eglot-servers-menu-items nil #'ignore))))

(defun rocq-menu-item-active-p (item)
  "Non-nil if the menu ITEM is active."
  (plist-get (append (seq-drop item 2) nil) :active))

(ert-deftest coq-eglot-servers-without-language-server ()
  "A Rocq without a language server, next to it or in `exec-path', cannot
be chosen: its menu item is inactive."
  (with-installation '("rocq")
    (let ((rocq (expand-file-name "rocq" bin))
          (exec-path (list bin))
          (coq-eglot-server-program nil))
      (should-not (coq-eglot-lsp-server-program rocq))
      (should-error (coq-eglot-set-rocq rocq) :type 'user-error)
      (let ((item (rocq-menu-item rocq)))
        (should (string-search "no language server" (aref item 0)))
        (should-not (rocq-menu-item-active-p item))))))

(ert-deftest coq-eglot-servers-language-server-in-exec-path ()
  "A Rocq without a language server next to it uses the one of
`exec-path', and its menu item says so."
  (with-installation '("rocq")
    (let ((rocq (expand-file-name "rocq" bin))
          (coq-eglot-server-program nil))
      (with-installation '("coq-lsp")
        (let ((exec-path (list bin)))
          (should (equal (coq-eglot-lsp-server-program rocq)
                         (expand-file-name "coq-lsp" bin)))
          (should (equal (coq-eglot-servers-check rocq) rocq))
          (let ((item (rocq-menu-item rocq)))
            (should (string-search "language server of exec-path"
                                   (aref item 0)))
            (should (rocq-menu-item-active-p item))))))))

(ert-deftest coq-eglot-servers-language-server-other-version ()
  "The language server of `exec-path' installed with another version of
Rocq is not used: it would check with its own version.  The menu item
of the Rocq is inactive."
  (cl-flet ((rocq-version (dir version)
              (let ((file (expand-file-name "rocq" dir)))
                (with-temp-file file
                  (insert (format "#!/bin/sh\necho 'The Rocq Prover, \
version %s'\n" version)))
                (set-file-modes file #o755)
                file)))
    (with-installation '()
      (let ((rocq (rocq-version bin "8.11.0"))
            (coq-eglot-server-program nil)
            (coq-prog--versions (make-hash-table :test #'equal)))
        (with-installation '("coq-lsp")
          (let ((exec-path (list bin)))
            (rocq-version bin "9.2.0")
            (should-not (coq-eglot-lsp-server-program rocq))
            (should-error (coq-eglot-servers-check rocq) :type 'user-error)
            (let ((item (rocq-menu-item rocq)))
              (should (string-search "no language server" (aref item 0)))
              (should-not (rocq-menu-item-active-p item)))
            ;; the same version
            (rocq-version bin "8.11.0")
            (clrhash coq-prog--versions)
            (should (equal (coq-eglot-lsp-server-program rocq)
                           (expand-file-name "coq-lsp" bin)))))))))

(ert-deftest coq-eglot-servers-language-server-next-to-link ()
  "The language server next to the file a link to Rocq points to comes
before the one of `exec-path'."
  (with-installation '("rocq" "rocq-lsp")
    (let ((real bin)
          (coq-eglot-server-program nil))
      (with-installation '("coq-lsp")
        (let ((exec-path (list bin))
              (links (make-temp-file "coq-eglot-links-" t)))
          (unwind-protect
              (let ((link (expand-file-name "rocq" links)))
                (make-symbolic-link (expand-file-name "rocq" real) link)
                (should (equal (coq-eglot-lsp-server-program link)
                               (expand-file-name "rocq-lsp" real)))
                (should-not (string-search "language server"
                                           (aref (rocq-menu-item link) 0))))
            (delete-directory links t)))))))

(ert-deftest coq-eglot-servers-language-server-exe ()
  "The language server next to Rocq is found with its suffix, like .exe
on MS Windows."
  (with-installation '("rocq.exe" "coq-lsp.exe")
    (let ((exec-suffixes '(".exe" ""))
          (exec-path nil)
          (coq-eglot-server-program nil))
      (should (equal (coq-eglot-lsp-server-program
                      (expand-file-name "rocq.exe" bin))
                     (expand-file-name "coq-lsp.exe" bin))))))

(ert-deftest coq-eglot-servers-language-server-remote ()
  "For a remote file, the language server is the one of its host.
Next to its Rocq or in its path, named there without remote prefix.
The host is simulated by the method mock of the tests of TRAMP: a
shell on the local machine, with its own path, `tramp-remote-path'."
  (require 'tramp)
  (add-to-list 'tramp-methods
               `("mock"
                 (tramp-login-program ,tramp-default-remote-shell)
                 (tramp-login-args (("-i")))
                 (tramp-remote-shell ,tramp-default-remote-shell)
                 (tramp-remote-shell-args ("-c"))
                 (tramp-connection-timeout 10)))
  (add-to-list 'tramp-default-host-alist `("\\`mock\\'" nil ,(system-name)))
  (with-installation '("rocq" "coq-lsp")
    (let* ((tramp-remote-path (list bin "/bin" "/usr/bin"))
           (exec-path nil)
           (coq-eglot-server-program nil)
           (rocq (expand-file-name "rocq" bin))
           (server (expand-file-name "coq-lsp" bin)))
      (tramp-cleanup-all-connections)
      (unwind-protect
          (progn
            (let ((default-directory (concat "/mock::" bin)))
              (should (equal (coq-eglot-lsp-server-program rocq) server))
              (should (equal (coq-eglot-lsp-server-program "/elsewhere/rocq")
                             server)))
            ;; not in the path of the local host
            (let ((default-directory temporary-file-directory))
              (should-not (coq-eglot-lsp-server-program "/elsewhere/rocq"))))
        (tramp-cleanup-all-connections)))))

(ert-deftest coq-eglot-servers-server-program ()
  "`coq-eglot-server-program' is the server of every Rocq, even with a
server next to it.  If not found, there is no server."
  (with-installation '("rocq" "coq-lsp")
    (let ((rocq (expand-file-name "rocq" bin)))
      (with-installation '("coq-lsp")
        (let ((coq-eglot-server-program (expand-file-name "coq-lsp" bin)))
          (should (equal (coq-eglot-lsp-server-program rocq)
                         coq-eglot-server-program))
          (should (equal (aref (rocq-menu-item rocq) 0)
                         (abbreviate-file-name rocq)))
          (cl-letf (((symbol-function 'coq-eglot-lsp-rocq) (lambda () rocq)))
            (should (equal (coq-eglot-lsp-server-command)
                           (cons coq-eglot-server-program
                                 coq-eglot-server-args))))))
      (let ((coq-eglot-server-program "/no/such/coq-lsp"))
        (should-not (coq-eglot-lsp-server-program rocq))
        (cl-letf (((symbol-function 'coq-eglot-lsp-rocq) (lambda () rocq)))
          (should (string-search
                   "/no/such/coq-lsp"
                   (cadr (should-error (coq-eglot-lsp-server-command)
                                       :type 'user-error)))))))))

(ert-deftest coq-eglot-servers-rocq-version-warning ()
  "A warning tells if the server is built with another version of Rocq
than the Rocq of its project, and only then."
  (let ((coq-eglot-lsp--server-rocqs (make-hash-table :test #'equal))
        (warnings nil))
    (puthash 'project "/my/rocq" coq-eglot-lsp--server-rocqs)
    (cl-letf (((symbol-function 'eglot--project) (lambda (_) 'project))
              ((symbol-function 'jsonrpc--process) (lambda (_) nil))
              ((symbol-function 'coq-prog-version)
               (lambda (rocq) (and (equal rocq "/my/rocq") "9.0.0")))
              ((symbol-function 'display-warning)
               (lambda (_type message &rest _) (push message warnings))))
      (coq-eglot-lsp--check-rocq-version 'server "9.0.0")
      (should-not warnings)
      ;; unknown version of the server
      (coq-eglot-lsp--check-rocq-version 'server nil)
      (should-not warnings)
      (coq-eglot-lsp--check-rocq-version 'server "9.2.0")
      (should (= (length warnings) 1))
      (should (string-search "Rocq 9.2.0" (car warnings)))
      (should (string-search "/my/rocq, Rocq 9.0.0" (car warnings)))
      ;; unknown Rocq of the server
      (setq warnings nil)
      (clrhash coq-eglot-lsp--server-rocqs)
      (coq-eglot-lsp--check-rocq-version 'server "9.2.0")
      (should-not warnings))))

(ert-deftest coq-eglot-servers-rocq-version-of-server ()
  "The server tells the version of Rocq it is built with, in the format
of the version of the Rocq program: the same one for the server next
to it."
  (skip-unless-server)
  (with-project '(("a.v" . "Definition a := 0.\n"))
    (with-current-buffer (visit "a.v")
      (let* ((rocq (coq-eglot-lsp-rocq))
             (versions nil)
             (record (lambda (_server version) (push version versions))))
        (skip-unless (equal (coq-eglot-lsp-server-program rocq)
                            (coq-eglot-lsp-server-next-to rocq)))
        (advice-add 'coq-eglot-lsp--check-rocq-version :before record)
        (unwind-protect
            (progn
              (coq-eglot-lsp-connect)
              (should (wait-until (lambda () versions) 10)))
          (advice-remove 'coq-eglot-lsp--check-rocq-version record))
        (should (equal (gethash (eglot--project (coq-eglot-lsp-current-server))
                                coq-eglot-lsp--server-rocqs)
                       rocq))
        (should (equal versions
                       (list (coq-prog-version rocq))))))))

(ert-deftest coq-eglot-servers-ask ()
  "With `proof-prog-name-ask', the Rocq of the project is asked when its
first server starts, once for the session."
  (with-project '(("a.v" . "Definition a := 0.\n"))
    (with-current-buffer (visit "a.v")
      (with-installation '("rocq" "coq-lsp")
        (let ((proof-prog-name-ask t)
              (rocq (expand-file-name "rocq" bin))
              (asked 0))
          (cl-letf (((symbol-function 'coq-eglot-servers-read)
                     (lambda (&rest _) (cl-incf asked) rocq)))
            (coq-eglot-lsp--ask-rocq)
            (should (equal (coq-eglot-lsp-project-rocq) rocq))
            (coq-eglot-lsp--ask-rocq)
            (should (= asked 1))))))))

(ert-deftest coq-eglot-servers-without-rocq-in-exec-path ()
  "Without Rocq in `exec-path', the Rocq of a project can be chosen, the
buffers of the project then use it."
  (skip-unless-server)
  (with-project '(("a.v" . "Definition a := 0.\n"))
    (with-current-buffer (visit "a.v")
      (let ((rocq (coq-prog-file (coq-eglot-lsp-rocq))))
        (without-user-rocq
          (let ((exec-path nil))
            (should-error (coq-eglot-lsp-default-rocq) :type 'user-error)
            (coq-eglot-servers-set-project-rocq rocq)
            (should (equal (coq-eglot-lsp-project-rocq (cons 'transient dir))
                           rocq))
            (should (equal (coq-eglot-lsp-rocq) rocq))
            (run #'coq-eglot-process-buffer)
            (should (= (coq-eglot-position)
                       (coq-eglot--skip-backward (point-max))))))))))

(ert-deftest coq-eglot-servers-local-requires ()
  "The Require sentences loading a library of the project, fully or
partially qualified, with or without From, not those of other libraries."
  (with-project '(("lib.v" . "Definition l := 0.\n")
                  ("sub/deep.v" . "Definition d := 0.\n")
                  ("a.v" . "From Stdlib Require Import Arith.
Require Import (* comment *) Proj.lib.
From Proj Require Export deep.
Require Import -(notations) lib.
Require Stdlib.Lists.List.
"))
    (with-current-buffer (visit "a.v")
      (should (equal (mapcar (lambda (bounds)
                               (line-number-at-pos (car bounds)))
                             (coq-eglot-compile-local-requires))
                     '(2 3 4)))
      (should (equal (coq-eglot-compile--required-names
                      (point-min) (line-end-position))
                     '((("Stdlib") "Arith")))))))

;;; With servers

(defmacro with-project-twins (twin-text &rest body)
  "Run BODY in a.v paired with b.v of TWIN-TEXT, in the same project.
The text of a.v is the one of eglot_slow.v.  Bound to `this' and `twin'."
  (declare (indent 1) (debug t))
  `(progn
     (skip-unless-server)
     (let ((slow (with-temp-buffer
                   (insert-file-contents "eglot_slow.v")
                   (buffer-string))))
       (with-project (list (cons "lib.v" "Definition l := 0.\n")
                           (cons "a.v" slow)
                           (cons "b.v" (or ,twin-text slow)))
         (let ((this (visit "a.v"))
               (twin (visit "b.v"))
               (coq-eglot-twin-synchronize nil))
           (with-current-buffer this
             (switch-to-buffer this)
             (delete-other-windows)
             (coq-eglot-twin-pair twin)
             ,@body))))))

(defun rocq-save-item-active-p ()
  "Non-nil if the menu item saving the Rocq of the project is active."
  (rocq-menu-item-active-p
   (car (last (coq-eglot-servers-menu-items (coq-eglot-lsp-rocq) #'ignore)))))

(ert-deftest coq-eglot-servers-twins-no-save ()
  "Between twins, the Rocq is not saved for the project, from either."
  (with-project-twins nil
    (should-not (rocq-save-item-active-p))
    (with-current-buffer twin
      (should-not (rocq-save-item-active-p)))
    (coq-eglot-twin-unpair)
    (should (rocq-save-item-active-p))
    (with-current-buffer twin
      (should (rocq-save-item-active-p)))))

(ert-deftest coq-eglot-servers-save-command ()
  "`coq-eglot-save-rocq' saves the Rocq of the project in its personal
file, not between twins."
  (with-project-twins nil
    (let ((file (expand-file-name ".dir-locals-2.el" dir))
          (rocq (coq-eglot-lsp-rocq)))
      (should-error (coq-eglot-save-rocq) :type 'user-error)
      (with-current-buffer twin
        (should-error (coq-eglot-save-rocq) :type 'user-error))
      (should-not (file-exists-p file))
      (coq-eglot-twin-unpair)
      (coq-eglot-save-rocq)
      (should (equal (coq-prog--read-settings file)
                     `((coq-mode (coq-prog-name . ,rocq))))))))

(defmacro with-load-path-file (project-file &rest body)
  "Run BODY in a Coq script buffer of a temporary directory, then delete it.
With a _CoqProject if PROJECT-FILE is non-nil.  Not visiting a file: no
server.  Bound to `messages', the messages so far."
  (declare (indent 1) (debug t))
  `(let ((dir (file-name-as-directory (make-temp-file "coq-eglot-lp-" t)))
         (messages nil))
     (unwind-protect
         (progn
           (when ,project-file
             (with-temp-file (expand-file-name "_CoqProject" dir)
               (insert "-R . Proj\n")))
           (with-temp-buffer
             (setq default-directory dir)
             (insert "Definition a := 0.\n")
             (setq-local coq-eglot-mode t)
             (setq-local comment-start "(* ")
             (setq-local comment-end " *)")
             (cl-letf (((symbol-function 'message)
                        (lambda (format &rest args)
                          (push (apply #'format-message format args)
                                messages))))
               ,@body)))
       (delete-directory dir t))))

(ert-deftest coq-eglot-servers-ask-load-path ()
  "`coq-eglot-ask-load-path' writes the load path in a file variable,
asks no other option, and reminds where they go.  Emptied, it is
removed."
  (with-load-path-file nil
    (let ((asked nil))
      (cl-letf (((symbol-function 'coq-ask-load-path)
                 (lambda (&optional old) (push old asked) '(("lib" "Bar"))))
                ((symbol-function 'read-string)
                 (lambda (&rest _) (error "Asked"))))
        (coq-eglot-ask-load-path))
      (should (equal asked '(nil)))
      (should (equal coq-load-path '(("lib" "Bar"))))
      (should (string-match-p "coq-load-path: ((\"lib\" \"Bar\"))"
                              (buffer-string)))
      (should-not (string-match-p "coq-prog-args" (buffer-string)))
      (should (string-match-p "_CoqProject" (car messages)))
      (cl-letf (((symbol-function 'coq-ask-load-path) #'ignore))
        (coq-eglot-ask-load-path))
      (should-not coq-load-path)
      (should-not (string-match-p "coq-load-path" (buffer-string))))))

(ert-deftest coq-eglot-servers-ask-load-path-project-file ()
  "`coq-eglot-ask-load-path' asks nothing for a file with a project file."
  (with-load-path-file t
    (let ((text (buffer-string)))
      (cl-letf (((symbol-function 'coq-ask-load-path)
                 (lambda (&rest _) (error "Asked")))
                ((symbol-function 'y-or-n-p) #'ignore))
        (coq-eglot-ask-load-path))
      (should (equal (buffer-string) text)))))

(defun twin-server (buffer)
  "The server of BUFFER, connected, or nil after 10 seconds."
  (with-current-buffer buffer
    (wait-until #'coq-eglot-lsp-current-server 10)))

(ert-deftest coq-eglot-servers-two-servers ()
  "Twins in one project share its server, unless Two Servers is on: then
the twin has a server of its own, with the same Rocq, and both are
checked at the same time."
  (with-project-twins nil
    (coq-eglot-lsp-connect)
    (with-current-buffer twin (coq-eglot-lsp-connect))
    (should (eq (twin-server this) (twin-server twin)))
    (should-not (coq-eglot-twin-two-servers-p))
    (coq-eglot-twin-toggle-two-servers)
    (should (coq-eglot-twin-two-servers-p))
    (should (twin-server twin))
    (should-not (eq (twin-server this) (twin-server twin)))
    (should (equal (with-current-buffer twin (server-program))
                   (server-program)))
    ;; both check at the same time
    (goto-char (point-max))
    (coq-eglot-goto-point)
    (with-current-buffer twin
      (goto-char (point-max))
      (coq-eglot-goto-point))
    (should (wait-until (lambda ()
                          (and (> (coq-eglot-position) (point-min))
                               (with-current-buffer twin
                                 (> (coq-eglot-position) (point-min)))))
                        30))
    (should (coq-eglot-checking-p))
    (should (with-current-buffer twin (coq-eglot-checking-p)))
    (wait-for-coq)
    (with-current-buffer twin (wait-for-coq))
    ;; shared again: the twin goes back to its beginning
    (cl-letf (((symbol-function 'yes-or-no-p) (lambda (_) t)))
      (coq-eglot-twin-toggle-two-servers))
    (should-not (coq-eglot-twin-two-servers-p))
    (with-current-buffer twin
      (should (= (coq-eglot-position) (point-min))))
    (should (> (coq-eglot-position) (point-min)))
    (should (eq (twin-server this) (twin-server twin)))))

(ert-deftest coq-eglot-servers-kill-own-server ()
  "Killing a twin with a server of its own stops this server, the other
twin keeps the server of the project."
  (with-project-twins nil
    (coq-eglot-twin-toggle-two-servers)
    (let ((own (twin-server twin))
          (shared (progn (coq-eglot-lsp-connect) (twin-server this))))
      (should own)
      (should-not (eq own shared))
      (with-current-buffer twin (set-buffer-modified-p nil))
      (kill-buffer twin)
      (should-not coq-eglot--twin)
      (should (wait-until (lambda () (not (jsonrpc-running-p own))) 5))
      (should (jsonrpc-running-p shared))
      (should (eq (coq-eglot-lsp-current-server) shared)))))

(ert-deftest coq-eglot-servers-twin-other-rocq ()
  "In the project of its twin, a twin gets another Rocq on a server of
its own, unless it requires a library of the project.  Unpaired, it
shares the server of the project again."
  (with-project-twins "Definition b := 0.\n"
    (let ((rocq (other-rocq))
          (program (coq-prog-file
                    (car (coq-eglot-lsp-server-command)))))
      (skip-unless rocq)
      (coq-eglot-twin-set-rocq rocq)
      (with-current-buffer twin
        (should (equal coq-eglot-lsp-own-rocq rocq))
        (should (coq-eglot-lsp-foreign-p))
        (should (twin-server twin))
        (should (equal (server-program) (server-of rocq)))
        ;; a library of the project cannot be compiled for it
        (should-error (coq-eglot-compile--check-version
                       (progn (goto-char (point-max))
                              (insert "Require Proj.lib.\n")
                              (coq-eglot-compile--require-sentences
                               (point-min) (point-max))))
                      :type 'user-error))
      (coq-eglot-lsp-connect)
      (should (twin-server this))
      (should (equal (server-program) program))
      ;; the Rocq of the project again: the server of the project
      (coq-eglot-twin-set-rocq (coq-eglot-lsp-default-rocq))
      (with-current-buffer twin
        (should-not coq-eglot-lsp-own-rocq))
      (should (eq (twin-server this) (twin-server twin)))
      ;; now it requires a library of the project
      (should-error (coq-eglot-twin-set-rocq rocq) :type 'user-error)
      (with-current-buffer twin
        (should-not coq-eglot-lsp-own-rocq)
        (goto-char (point-max))
        (delete-region (line-beginning-position 0) (point)))
      (coq-eglot-twin-set-rocq rocq)
      (with-current-buffer twin (should coq-eglot-lsp-own-rocq))
      (coq-eglot-twin-unpair)
      (with-current-buffer twin
        (should-not coq-eglot-lsp-own-rocq)
        (should (eq (twin-server twin) (twin-server this)))))))

(ert-deftest coq-eglot-servers-project-rocq ()
  "Another Rocq for a project restarts all its buffers, after
confirmation if one has a processed part."
  (skip-unless-server)
  (with-project '(("a.v" . "Definition a := 0.\n")
                  ("b.v" . "Definition b := 0.\n"))
    (let ((a (visit "a.v")) (b (visit "b.v"))
          (rocq nil) (program nil) (asked nil))
      (with-current-buffer a
        (setq rocq (other-rocq)
              program (coq-prog-file (coq-eglot-lsp-rocq)))
        (skip-unless rocq)
        (run #'coq-eglot-process-buffer)
        (should (> (coq-eglot-position) (point-min)))
        ;; refused: nothing changes
        (cl-letf (((symbol-function 'yes-or-no-p)
                   (lambda (prompt) (setq asked prompt) nil)))
          (should-error (coq-eglot-set-rocq rocq) :type 'user-error))
        (should (string-search "a.v" asked))
        (should-not (string-search "b.v" asked))
        (should (> (coq-eglot-position) (point-min)))
        ;; fixed by its first server
        (should (coq-prog-same-p
                 (coq-eglot-lsp-project-rocq (cons 'transient dir))
                 program))
        ;; accepted
        (cl-letf (((symbol-function 'yes-or-no-p) (lambda (_) t)))
          (coq-eglot-set-rocq rocq))
        (should (= (coq-eglot-position) (point-min)))
        (should (equal (coq-eglot-lsp-project-rocq (cons 'transient dir)) rocq))
        (should (twin-server a))
        (should (equal (server-program) (server-of rocq))))
      ;; the other file of the project too
      (with-current-buffer b
        (should (equal (coq-eglot-lsp-rocq) rocq))
        (run #'coq-eglot-process-buffer)
        (should (eq (coq-eglot-lsp-current-server)
                    (with-current-buffer a (coq-eglot-lsp-current-server)))))
      ;; the same Rocq again: nothing to do
      (with-current-buffer a
        (coq-eglot-set-rocq rocq)
        (should (equal (server-program) (server-of rocq))))
      )))

(provide 'coq-eglot-test-servers)

;;; coq-eglot-test-servers.el ends here

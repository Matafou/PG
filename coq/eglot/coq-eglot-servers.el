;;; coq-eglot-servers.el --- The Rocq checking a project  -*- lexical-binding:t -*-

;; This file is part of Proof General.

;; Portions © Copyright 2026  Pierre Courtieu

;; Authors: Pierre Courtieu
;; Maintainer: Pierre Courtieu <Pierre.Courtieu@cnam.fr>

;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:
;;
;; Which Rocq checks the script buffers: an installation of Rocq is
;; designated by its program rocq (or coqtop), like `coq-prog-name' for
;; Proof General; its language server is next to it, or else in
;; `exec-path' if installed with the same version of Rocq, see
;; `coq-eglot-lsp-server-program'.  The candidates and the Rocq chosen
;; for a project are common to the backends, see coq-prog.el: those
;; without any language server cannot be chosen.
;;
;; The Rocq is a setting of the project, see `coq-eglot-lsp-project':
;; all the files of a project are checked by the same Rocq, which
;; compiles their libraries; an isolated file is a project of its own.
;; Unless chosen, the Rocq of a project is the one of `coq-prog-name'
;; if set by the user, or else of `exec-path', until its first server
;; starts, see `coq-eglot-lsp-project-rocq': an opam switch selected
;; after visiting a file is taken into account.  Choosing another one
;; stops the server of the project, after confirmation if some buffers
;; go back to their beginning.  The choice holds for the session: a
;; .dir-locals.el file setting `coq-prog-name' is neither written nor
;; changed, the choice takes precedence over it.  The only exception is
;; a twin in the project of its twin, see `coq-eglot-twin-set-rocq'.

;;; Code:

(require 'cl-lib)
(require 'subr-x)
(require 'coq-system)
(require 'coq-prog)
(require 'coq-eglot)

;;; Installations

;; The candidates, their labels and versions, and how to ask one are
;; common to the backends, see coq-prog.el: here is what the language
;; server adds.

(defun coq-eglot-servers--usable-p (rocq)
  "Non-nil if the Rocq program ROCQ has a language server.
See `coq-eglot-lsp-server-program'."
  (and (coq-eglot-lsp-server-program rocq) t))

(defun coq-eglot-servers--server-note (rocq)
  "Where the language server of the Rocq program ROCQ is, for menus.
Nothing if it is next to ROCQ or set by `coq-eglot-server-program'."
  (cond
   ((not (coq-eglot-lsp-server-program rocq)) ", no language server")
   ((or coq-eglot-server-program (coq-eglot-lsp-server-next-to rocq)) "")
   (t ", language server of exec-path")))

(defun coq-eglot-servers-describe (label rocq)
  "Name of the Rocq program ROCQ in menus: LABEL and its version.
And where its language server is, see `coq-eglot-servers--server-note'."
  (coq-prog-describe label rocq #'coq-eglot-servers--server-note))

(defun coq-eglot-servers-check (rocq)
  "Signal a user error if the Rocq program ROCQ has no language server.
See `coq-eglot-lsp-server-program'.  Return ROCQ."
  (unless (coq-eglot-lsp-server-program rocq)
    (user-error "Coq: no language server (rocq-lsp or coq-lsp) next to %s \
nor in exec-path for its version of Rocq, see `coq-eglot-server-program'"
                rocq))
  rocq)

(defun coq-eglot-servers-read (prompt &optional current)
  "Ask a Rocq program with a language server with PROMPT, return it.
See `coq-prog-read'.  CURRENT, a Rocq program, is the default."
  (coq-prog-read prompt current #'coq-eglot-servers--usable-p
                 #'coq-eglot-servers--server-note #'coq-eglot-servers-check))

;;; The Rocq of a project

(defun coq-eglot-servers-project-buffers ()
  "Script buffers checked by the Rocq of the project of the current buffer.
Those sharing its server, or a server of another directory of its
repository, see `coq-eglot-lsp--common-project'.  Not those with a
server of their own, see `coq-eglot-lsp-own-rocq'."
  (let ((project (coq-eglot-lsp--common-project (coq-eglot-lsp-project-id))))
    (seq-filter (lambda (buffer)
                  (with-current-buffer buffer
                    (and (bound-and-true-p coq-eglot-mode)
                         (not coq-eglot-lsp-own-rocq)
                         (equal (coq-eglot-lsp--common-project
                                 (coq-eglot-lsp-project-id))
                                project))))
                (buffer-list))))

(defun coq-eglot-servers--started-p (buffer)
  "Non-nil if BUFFER would lose something by restarting.
It has a processed part or a check running."
  (with-current-buffer buffer
    (or (> (coq-eglot-position) (point-min))
        (coq-eglot-checking-p))))

(defun coq-eglot-servers-confirm-restart (buffers rocq)
  "Ask whether BUFFERS may go back to their beginning with ROCQ.
Only those with a processed part or a check running count.  Signal a
user error if not."
  (let ((started (seq-filter #'coq-eglot-servers--started-p buffers)))
    (when (and started
               (not (yes-or-no-p
                     (format "Coq: %s will go back to the beginning, \
checked by %s.  Continue? "
                             (mapconcat #'buffer-name started ", ")
                             (coq-eglot-servers-describe
                              (coq-prog-label rocq) rocq)))))
      (user-error "Coq: Rocq not changed"))))

(defun coq-eglot-set-rocq (rocq)
  "Check the files of the project of the current buffer with ROCQ.
ROCQ is a Rocq program, rocq or coqtop, with a language server, see
`coq-eglot-lsp-server-program': it designates an installation of Rocq.
The server of the project stops, after confirmation if buffers of the
project go back to their beginning.  For this session: a .dir-locals.el
setting `coq-prog-name' does not change, ROCQ takes precedence.  A
buffer with a server of its own, a twin, changes alone, see
`coq-eglot-twin-set-rocq'.
Interactively, ask among the candidates, see `coq-prog-candidates'."
  (interactive
   (with-current-buffer (coq-eglot-script-buffer)
     (list (coq-eglot-servers-read
            (format "Rocq of %s: " (coq-eglot-lsp-project-name))
            (ignore-errors (coq-eglot-lsp-rocq))))))
  (coq-eglot-servers-check rocq)
  (with-current-buffer (coq-eglot-script-buffer)
    (if (and coq-eglot-lsp-own-rocq (fboundp 'coq-eglot-twin-set-rocq)
             coq-eglot--twin)
        (coq-eglot-twin-set-rocq rocq (current-buffer))
      (coq-eglot-servers-set-project-rocq rocq))))

(defun coq-eglot-servers-set-project-rocq (rocq)
  "Check the files of the project of the current buffer with ROCQ.
See `coq-eglot-set-rocq'."
  (let ((project (coq-eglot-lsp-project-id))
        (buffers (coq-eglot-servers-project-buffers)))
    (if (coq-prog-same-p
         rocq (ignore-errors (coq-eglot-lsp-default-rocq)))
        (message "Coq: %s is already checked by %s"
                 (coq-eglot-lsp-project-name project)
                 (coq-prog-label rocq))
      (coq-eglot-servers-confirm-restart buffers rocq)
      (coq-eglot-stop-server-of-buffers
       buffers (lambda () (coq-eglot-lsp-set-project-rocq project rocq)))
      ;; no buffer to stop, like when none is visited yet
      (coq-eglot-lsp-set-project-rocq project rocq)
      ;; without waiting, the commands wait for it to connect
      (when (memq (current-buffer) buffers)
        (coq-eglot-lsp-connect))
      (message "Coq: %s is checked by %s%s"
               (coq-eglot-lsp-project-name project)
               (coq-eglot-servers-describe (coq-prog-label rocq) rocq)
               (if (seq-some (lambda (buffer)
                               (local-variable-p 'coq-prog-name buffer))
                             buffers)
                   ", instead of its .dir-locals.el for this session"
                 "")))))

;;; Saving

(defconst coq-eglot-servers--twins-no-save
  "Not between twins: which Rocq is the one of the project?"
  "Why the Rocq of a pair of twins is not saved for the project.
Neither twin is known to be the reference or the trial.")

(defun coq-eglot-save-rocq ()
  "Save the Rocq of the project of the script buffer for the next sessions.
In the personal file .dir-locals-2.el of the project, not to be
versioned, see `coq-prog-save'; like the item Save for the Project
\(personal) of the menu Rocq Version.  Not between twins, see
`coq-eglot-twin-pair'."
  (interactive)
  (with-current-buffer (coq-eglot-script-buffer)
    (when (buffer-live-p coq-eglot--twin)
      (user-error "Coq: Rocq not saved.  %s" coq-eglot-servers--twins-no-save))
    (coq-prog-save (coq-eglot-lsp-rocq))))

;;; Load path of a file

(defun coq-eglot-ask-load-path ()
  "Ask the load path of the script file, set it as a file variable.
The directories of `coq-load-path', in the local variables list at the
end of the file, for this file only.  The server gets only them, as -R
and -Q: the other options of Rocq go in a project file (_CoqProject),
with -arg.  Not for a file with a project file, which gives the options
of its files: offer to open it instead.  The server reads the load path
when it starts, see `coq-eglot-lsp--contact'.  The Proof General
backend also asks the other options, see `coq-ask-insert-coq-args'."
  (interactive)
  (with-current-buffer (coq-eglot-script-buffer)
    (let ((project-file (coq-project-file)))
      (if project-file
          (when (y-or-n-p (format "Coq: the options of Rocq are those of \
%s, open it? "
                                  (abbreviate-file-name project-file)))
            (find-file project-file))
        (let ((loadpath (coq-ask-load-path
                         (local-vars-list-get-safe 'coq-load-path))))
          (if loadpath
              (add-file-local-variable 'coq-load-path loadpath)
            (delete-file-local-variable 'coq-load-path))
          (setq-local coq-load-path loadpath)
          (message "Coq: options other than -R and -Q go in a project \
file (_CoqProject), with -arg%s"
                   (if (coq-eglot-lsp-current-server)
                       ".  C-c C-x stops the server, the next command \
starts it with this load path"
                     "")))))))

;;; Menus

(defun coq-eglot-servers-menu-items (current action)
  "Menu items choosing a Rocq, see `coq-prog-menu-items'.
CURRENT is the Rocq program in use, selected.  ACTION is a function
called with the Rocq program chosen.  Those without a language server
are inactive.  In a pair of twins, CURRENT is not saved for the
project: neither twin is known to be the reference or the trial."
  (coq-prog-menu-items current action #'coq-eglot-servers--usable-p
                       #'coq-eglot-servers--server-note
                       #'coq-eglot-servers-check
                       (and (buffer-live-p coq-eglot--twin)
                            coq-eglot-servers--twins-no-save)))

(defun coq-eglot-servers-menu (_items)
  "Submenu choosing the Rocq of the project of the script buffer.
A :filter of `easy-menu-define', see `coq-eglot-set-rocq'."
  (let ((buffer (ignore-errors (coq-eglot-script-buffer))))
    (if (not buffer)
        (list ["No script buffer" ignore :active nil])
      (with-current-buffer buffer
        (coq-eglot-servers-menu-items
         (ignore-errors (coq-eglot-lsp-rocq))
         (lambda (rocq)
           (with-current-buffer buffer
             (coq-eglot-set-rocq rocq))))))))

(provide 'coq-eglot-servers)

;;; coq-eglot-servers.el ends here

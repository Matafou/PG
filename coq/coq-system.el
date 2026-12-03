;;; coq-system.el --- common part of compilation feature  -*- lexical-binding:t -*-

;; This file is part of Proof General.

;; Portions © Copyright 1994-2012  David Aspinall and University of Edinburgh
;; Portions © Copyright 2003-2021  Free Software Foundation, Inc.
;; Portions © Copyright 2001-2017  Pierre Courtieu
;; Portions © Copyright 2010, 2016  Erik Martin-Dorel
;; Portions © Copyright 2011-2013, 2016-2017  Hendrik Tews
;; Portions © Copyright 2015-2017  Clément Pit-Claudel

;; Authors: Hendrik Tews, Pierre Courtieu
;; Maintainer: Pierre.Courtieu<Pierre.Courtieu@cnam.fr>

;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:
;;
;; This file holds constants, options and some general functions for
;; setting Coq command arguments.  Some code is dedicated as a light
;; support for older versions of Coq.
;;

;;; Code:

(require 'cl-lib)
(require 'seq)
(require 'subr-x)                       ;string-join
(require 'coq-mode)                     ;for coq-prog-name
(require 'coq-project)                  ;load path and project file

;; Here, not in coq-project.el, so that the uses below compile without
;; warning.
(make-obsolete-variable 'coq-load-path-include-current "Coq 8.5 does not need it" "4.3")

(defvar coq-prog-args)
(defvar coq-debug)
;; Set by the backend, see `coq-pg-detect-programs' for Proof General.
(defvar proof-prog-name)

;; Regular files should be of the form "valid_modulename.v" coq
;; accepts lots of things as letter, this is probably much stricter.
;; In practice it should be OK though, except maybe for non latin
;; characters.
(defun coq-regular-filename-p (s)
  (let ((noext (file-name-base s)))
    (string-match-p "\\`[[:alpha:]_][[:alnum:]_]*\\'" noext)))

;; Also defined, with the same default, by `defpgcustom prog-env' in
;; pg-custom.el; Proof General passes it to the Coq process.
(defcustom coq-prog-env nil
  "List of environment settings to pass to Coq process.
On Windows you might need something like:
  (setq coq-prog-env \\='(\"HOME=C:\\Program Files\\Coq\\\"))"
  :group 'coq)

(defvar coq--rocq-cli-cache nil
  "Results of `coq-detect-rocq-cli'.
An alist from (REMOTE COMMAND EXEC-PATH) to the result for COMMAND.")

;; We just call "rocq" and look the error message that should mention
;; subcommands
(defun coq-detect-rocq-cli (&optional coq-command)
  "Return non nil if the detected Coq/Rocq executable obeys the Rocq CLI.
If COQ-COMMAND is non nil, test this executable instead.  The result
is cached for the command, the remote host of `default-directory' and
`exec-path'; a command that cannot be run is not cached."
  (let* ((coq-command (or coq-command (bound-and-true-p proof-prog-name)
                          (coq-autodetect-progname)))
         (key (list (file-remote-p default-directory) coq-command exec-path))
         (cached (assoc key coq--rocq-cli-cache)))
    (if cached
        (cdr cached)
      (condition-case nil
          (let ((result
                 (and (string-match-p
                       "Supported subcommands:"
                       (with-output-to-string
                         (process-file coq-command nil standard-output)))
                      t)))
            (push (cons key result) coq--rocq-cli-cache)
            result)
        (error nil)))))

(defun coq-detect-coqdep ()
  "Detect coqdep program to use."
  (if (coq-detect-rocq-cli) (coq-detect-prog-gen "rocq")
    (coq-detect-prog-gen "coqdep")))

;; We return the executable coqtop or rocq. But not the rocq option
;; (dep, c, top)) triggering the particular tool.
(defcustom coq-dependency-analyzer nil
  "Command to invoke coqdep, or nil to detect when Coq starts.
When nil, coqdep or rocq is searched next to the program in
`proof-prog-name' if it has a directory, otherwise in `exec-path'.  Lisp
codes should call `coq--dependency-analyzer' function to get the command
to run."
  :type '(choice (const :tag "Detect automatically" nil)
                 (string :tag "Program name or path"))
  :safe 'stringp
  :group 'coq)

(defvar coq--detected-dependency-analyzer nil
  "The coqdep command detected when Coq was last started.
This value is set and managed by `coq-pg-detect-programs'.")

(defun coq--dependency-analyzer ()
  "Return the coqdep command to run."
  (or coq-dependency-analyzer           ; user-set value
      coq--detected-dependency-analyzer ; `coq-pg-detect-programs'-set value
      (coq-detect-coqdep)))             ; fallback value

(defun coq-detect-coqc ()
  "Detect coqc program to use."
  (if (coq-detect-rocq-cli) (coq-detect-prog-gen "rocq")
    (coq-detect-prog-gen "coqc")))

(defcustom coq-compiler nil
  "Command to invoke the Coq compiler, or nil to detect when Coq starts.
When nil, coqc or rocq is searched next to the program in
`proof-prog-name' if it has a directory, otherwise in `exec-path'.  Lisp
codes should call `coq--compiler' function to get the command to run."
  :type '(choice (const :tag "Detect automatically" nil)
                 (string :tag "Program name or path"))
  :safe 'stringp
  :group 'coq)

(defvar coq--detected-compiler nil
  "The coqc command detected when Coq was last started.
This value is set and managed by `coq-pg-detect-programs'.")

(defun coq--compiler ()
  "Return the coqc program to use."
  (or coq-compiler
      coq--detected-compiler
      (coq-detect-coqc)))

(defcustom coq-pinned-version nil
  "Manual Coq version override (rarely needed).
There should be no need to set this value unless you use old trunk versions from
the Coq GitHub repository.  For Coq versions with decent version numbers
Proof General detects the version automatically and adjusts itself.  This
variable should contain nil or a version string."
  :type 'string
  :group 'coq)

(defvar coq-autodetected-version nil
  "Version of Coq, as autodetected by `coq-autodetect-version'.")

(defvar coq-autodetected-help nil
  "Options of Coq, as autodetected by `coq-autodetect-options'.
This variable contains the output of \"coqtop -help\"")

;;; error symbols

;; coq-unclassifiable-version
;;
;; This error is signaled with one data item -- the bad version string

(put 'coq-unclassifiable-version 'error-conditions
     '(error coq-unclassifiable-version))

(put 'coq-unclassifiable-version 'error-message
     "Proof General cannot classify your Coq version")


;;; version detection code

(defun coq-version (&optional may-recompute)
  "Return the precomputed version of the current Coq toolchain.
With MAY-RECOMPUTE, try auto-detecting it if it isn't available."
  (or coq-pinned-version
      coq-autodetected-version
      (when may-recompute
        (coq-autodetect-version))))

(defun coq-show-version ()
  "Show the version of Coq currently in use.
If it doesn't look right, try `coq-autodetect-version'."
  (interactive)
  (let ((version (coq-version nil)))
    (if version
        (message "Using Coq v%s" coq-autodetected-version)
      (message "Coq version unknown at this time. Use `coq-autodetect-version' to autodetect."))))

(defun coq-callcoq (option &optional expectedretv)
  "Call coqtop with the given OPTION and return the output.
The given option should make coqtop return immediately.
Optionally check the return code and return nil if the check
fails.  Return also nil on other kinds of errors (e.g., `coq-prog-name'
not found).
This function supports calling coqtop via tramp.
This function must not rely on coq-autodetect-version, it would be a cycle."
  (let* ((coq-command (or (bound-and-true-p proof-prog-name) coq-prog-name
                          (coq-autodetect-progname)))
         ;; test the executable we call, not another one
         (coq-args (if (coq-detect-rocq-cli coq-command) (list "top" option) (list option)))
         retv)
    (condition-case nil
        ;; Fail gracefully if rocq/coq executable not found.  No
        ;; `with-temp-buffer' here: the process must run in the
        ;; environment of the current buffer (e.g., for direnv).
        (let ((output (with-output-to-string
                        (setq retv (apply 'process-file coq-command nil
                                          standard-output nil coq-args)))))
          (if (or (not expectedretv) (equal retv expectedretv)) output))
      (error
       (message "Warning: No Coq/Rocq version detected yet (tried \"%s\")." coq-command)
       (message "ProofGeneral will not be able to start a prover session until you have one in your path.")
       nil))))

(defun coq-autodetect-version (&optional interactive-p)
  "Detect and record the version of Coq currently in use.
Interactively (with INTERACTIVE-P), show that number."
  (interactive '(t))
  (setq coq-autodetected-version nil)
  (let* ((str (coq-callcoq "-v" 0))
         (mtch (and str (string-match "version \\([^ \r\n]+\\)" str))))
    (when mtch
      (setq coq-autodetected-version (match-string 1 str))))
  (when interactive-p (coq-show-version))
  coq-autodetected-version)

(defun coq-autodetect-help (&optional _interactive-p)
  "Record the output of coqtop -help in `coq-autodetected-help'."
  (interactive '(t))
  (let ((coq-output (coq-callcoq "-help")))
    (setq coq-autodetected-help (or coq-output ""))))

(defun coq--version< (v1 v2)
  "Compare Coq versions V1 and V2.
If V1 or V2 is not a valid version number, return nil."
  ;; -snapshot is only supported by Emacs 24.5, not 24.3
  (let ((version-regexp-alist `(("^[-_+ ]?snapshot$" . -4)
                                ("^pl$" . 0)
                                ,@version-regexp-alist)))
    (condition-case nil (version< v1 v2) (error nil))))

(defun coq--version-at-least (version default)
  "Return non-nil if the auto-detected version of Coq is >= VERSION.
If the version cannot be detected, use DEFAULT instead.  Return nil if
it is not a valid version number."
  (not (coq--version< (or (coq-version t) default) version)))

(defun coq--version-before (version default)
  "Return non-nil if the auto-detected version of Coq is < VERSION.
If the version cannot be detected, use DEFAULT instead.  Return nil if
it is not a valid version number."
  (coq--version< (or (coq-version t) default) version))

(defun coq--pre-v85 ()
  "Return non-nil if the auto-detected version of Coq is < 8.5.
Returns nil if the version can't be detected."
  (coq--version-before "8.5snapshot" "8.5"))

(defun coq--post-v86 ()
  "Return t if the auto-detected version of Coq is >= 8.6.
Return nil if the version cannot be detected."
  (coq--version-at-least "8.6" "8.5"))

(defun coq--post-v809 ()
  "Return t if the auto-detected version of Coq is >= 8.9.
Return nil if the version cannot be detected."
  (coq--version-at-least "8.9alpha" "8.8"))

(defun coq--post-v810 ()
  "Return t if the auto-detected version of Coq is >= 8.10.
Return nil if the version cannot be detected."
  (coq--version-at-least "8.10alpha" "8.9"))

(defun coq--post-v811 ()
  "Return t if the auto-detected version of Coq is >= 8.11.
Return nil if the version cannot be detected."
  (coq--version-at-least "8.11" "8.10"))

(defun coq--post-v814 ()
  "Return t if the auto-detected version of Coq is >= 8.14.
Return nil if the version cannot be detected."
  (coq--version-at-least "8.14" "8.13"))

(defun coq--pre-v816 ()
  "Return t if the auto-detected version of Coq is < 8.16.
Return nil if the version cannot be detected."
  (coq--version-before "8.16" "8.16"))

(defun coq--is-v817 ()
  "Return t if the auto-detected version of Coq is some 8.17 version.
Return nil if the version cannot be detected."
  (and (coq--version-at-least "8.17" "8.16")
       (coq--version-before "8.18alpha" "8.16")))

(defun coq--post-v818 ()
  "Return t if the auto-detected version of Coq is >= 8.19alpha.
Return nil if the version cannot be detected."
  (coq--version-at-least "8.19alpha" "8.18"))

(defun coq--post-v92 ()
  "Return t if the auto-detected version of Coq is >= 9.2+alpha.
Return nil if the version cannot be detected."
  (coq--version-at-least "9.2+alpha" "9.1"))

(defun coq--supports-topfile ()
  "Return t if \"-topfile\" appears in coqtop options."
  (string-match "-topfile" coq-autodetected-help)
)

(defcustom coq-www-home-page "http://coq.inria.fr/"
  "Coq home page URL."
  :type 'string
  :group 'coq)

;; it is better to inform coqtop of the name of the current module
;; using the -topfile option, so that coqtop understands references
;; to it. But don't insist if this would fail (because of wrong
;; file name): Some people want to script .v files without ever
;; compiling them.
(defun coq-topfile-prog-arg ()
  (when (and (coq--supports-topfile) buffer-file-name)
    (if (coq-regular-filename-p buffer-file-name)
        (cons "-topfile" (cons buffer-file-name nil))
      (message "Warning: buffer %s seems not compilable," buffer-file-name)
      (message "probably because of its name, no -topfile option set.")
      nil)))


(defun coq-include-prog-args (loadpath &optional current-directory pre-v85)
  "Build a list of options for coqdep.
LOADPATH, CURRENT-DIRECTORY, PRE-V85: see `coq-include-options'."
  (coq-include-options loadpath current-directory pre-v85))

(defun coq--clean-prog-args (args)
  "Return ARGS without the entries added by `coq-coqtop-prog-args' and such.

Such entries are currently -emacs and -topfile."
  (pcase args
    ((or `("-emacs" . ,rest) `("top" . ,rest) `("c" . ,rest) `("dep" . ,rest)
         `("-topfile" . (,(pred (apply-partially #'equal buffer-file-name)) . ,rest)))
     (coq--clean-prog-args rest))
    (`(,car . ,cdr)
     (cons car (coq--clean-prog-args cdr)))
    (_ args)))


(defun coq-common-prog-args (loadpath &optional current-directory pre-v85)
  "Build a list of options common for coqc and coqtop and coqdep.
LOADPATH, CURRENT-DIRECTORY, PRE-V85: see `coq-include-options'."
;; coqtop always adds the current directory to the LoadPath, so don't
  ;; include it in the -Q options.
  (append (coq--clean-prog-args coq-prog-args)
          (let* ((coq-load-path-include-current nil)
                 (cmd (coq-include-prog-args loadpath current-directory pre-v85)))
            cmd)))

(defun coq-coqdep-prog-args (loadpath &optional current-directory pre-v85)
  "Build a list of option for coqdep."
  (append
   (if (coq-detect-rocq-cli) (list "dep") nil)
   (coq-include-prog-args loadpath current-directory pre-v85)))

(defun coq-coqc-prog-args (loadpath &optional current-directory pre-v85)
  "Build a list of options for coqc.
LOADPATH, CURRENT-DIRECTORY, PRE-V85: see `coq-include-options'."
  ;; coqtop always adds the current directory to the LoadPath, so don't
  ;; include it in the -Q options.
  (append (if (coq-detect-rocq-cli) (list "c") nil)
          (coq-common-prog-args loadpath current-directory pre-v85)))

;; coq-coqtop-prog-args is the user-set list of arguments to pass to
;; Coq process, see 'defpacustom prog-args' in pg-custom.el for
;; documentation.

(defun coq-coqtop-prog-args (loadpath &optional current-directory pre-v85)
  ;; coqtop always adds the current directory to the LoadPath, so don't
  ;; include it in the -Q options. This is not true for coqdep.
  "Build a list of options for coqc.
LOADPATH, CURRENT-DIRECTORY, PRE-V85: see `coq-coqc-prog-args'."
  (append
   (if (coq-detect-rocq-cli) (list "top") nil)
   (list "-emacs")
   (coq-topfile-prog-arg)
   (coq-common-prog-args loadpath current-directory pre-v85)))

(defun coq-prog-args ()
  "Recompute `coq-load-path' before calling `coq-coqtop-prog-args'."
  (coq-load-project-file)
  (coq-autodetect-version)
  (coq-autodetect-help)
  (coq-coqtop-prog-args coq-load-path))

;;; Choosing Rocq
;;
;; An installation of Rocq is designated by its program rocq (or
;; coqtop), like `coq-prog-name'.  The candidates are those of the opam
;; switches, if opam is installed, the one found in `exec-path', and
;; the programs designated during the session.  The Rocq is a setting
;; of the project, see `coq-project-id': all the files of a project
;; are checked by the same Rocq, which compiles their libraries.  The
;; choice holds for the session and takes precedence over
;; `coq-prog-name', even when set by a .dir-locals.el file, which is
;; neither written nor changed.  The backends choose with the commands
;; `coq-set-rocq' (Proof General) and `coq-eglot-set-rocq' (Eglot).
;; For the next sessions, `coq-prog-save' sets `coq-prog-name' in the
;; personal file .dir-locals-2.el of the project, not versioned.
;;
;; The programs are on the host of `default-directory', which may be
;; remote (TRAMP), like the process of Coq: they are looked for and run
;; there, see `coq-prog-executable-find' and `coq-prog-process-lines',
;; and named there, without the remote prefix of Emacs.

(defconst coq-prog--names '("rocq" "coqtop")
  "Names of the Rocq program, tried in this order.")

(defvar coq-prog--designated nil
  "Rocq programs designated during the session, file names for Emacs.
With their remote prefix on a remote host.  The most recent first, see
`coq-prog-read-executable'.")

(defvar coq-prog--candidates nil
  "Cache of the installations found, see `coq-prog-candidates'.
An alist (HOST . CANDIDATES), HOST the remote prefix, nil for the local
host, see `coq-prog--host'.  See `coq-prog-rescan'.")

(defvar coq-prog--versions (make-hash-table :test #'equal)
  "Cache of `coq-prog-version', by host and file name.")

(defvar coq-prog--project-progs (make-hash-table :test #'equal)
  "Rocq programs of the projects for the session, by project.
See `coq-project-id' and `coq-set-project-prog'.")

(defun coq-prog--host ()
  "Remote prefix of `default-directory', like /ssh:host:, or nil if local.
See `file-remote-p'."
  (file-remote-p default-directory))

(defun coq-prog--remote (file)
  "Name for Emacs of FILE, a file name on the host of `default-directory'.
With the remote prefix of the host, if remote."
  (let ((host (coq-prog--host)))
    (if (and host (not (file-remote-p file)))
        (concat host file)
      file)))

(defun coq-prog--local (file)
  "Name of FILE on its host, without remote prefix, for its programs."
  (or (file-remote-p file 'localname) file))

(defun coq-prog-executable-in (names dir)
  "The first of the programs NAMES in directory DIR, a file name, or nil.
With the suffixes of the executables of the system, like .exe on
MS Windows, see `exec-suffixes'.  DIR is on the host of
`default-directory', the result too, without remote prefix."
  (let ((dir (coq-prog--remote dir)))
    (seq-some (lambda (name)
                (let ((file (locate-file name (list dir) exec-suffixes
                                         (lambda (file)
                                           (and (file-executable-p file)
                                                (not (file-directory-p
                                                      file)))))))
                  (and file (coq-prog--local file))))
              names)))

(defun coq-prog-executable-find (program)
  "Absolute file name of the executable PROGRAM, or nil if not found.
Like `executable-find', on the host of `default-directory', without
remote prefix.  On a remote host, in its path, Emacs 27 or later."
  (cond
   ((not (coq-prog--host)) (executable-find program))
   ((file-name-absolute-p program)
    (coq-prog-executable-in (list (file-name-nondirectory program))
                            (file-name-directory program)))
   (t (let ((file (ignore-errors
                    (with-no-warnings (executable-find program t)))))
        (and file (coq-prog--local file))))))

(defun coq-prog--program-in (bin)
  "The first of rocq and coqtop in directory BIN, or nil."
  (coq-prog-executable-in coq-prog--names bin))

(defun coq-prog-process-lines (program &rest args)
  "Output lines of PROGRAM with ARGS, or nil if it fails.
Run on the host of `default-directory', see `process-file'.  Without
the trailing carriage returns of MS Windows."
  (with-temp-buffer
    (and (eq 0 (ignore-errors
                 (apply #'process-file program nil '(t nil) nil args)))
         (mapcar #'string-trim-right
                 (split-string (buffer-string) "\n" t)))))

(defun coq-prog--opam (&rest args)
  "Output lines of opam with ARGS, or nil if opam is absent or fails."
  (and (coq-prog-executable-find "opam")
       (apply #'coq-prog-process-lines "opam" args)))

(defun coq-prog--opam-progs ()
  "Rocq programs of the opam switches, a list of (LABEL . FILE).
LABEL is the name of the switch, or the directory of a local switch."
  (let ((root (car (coq-prog--opam "var" "root"))))
    (delq nil
          (mapcar (lambda (switch)
                    (let* ((local (file-name-absolute-p switch))
                           (prefix (if local
                                       (expand-file-name "_opam" switch)
                                     (and root (expand-file-name switch root))))
                           (program (and prefix
                                         (coq-prog--program-in
                                          (expand-file-name "bin" prefix)))))
                      (and program
                           (cons (if local
                                     (file-name-nondirectory
                                      (directory-file-name switch))
                                   switch)
                                 program))))
                  (coq-prog--opam "switch" "list" "--short")))))

(defun coq-prog--name (program)
  "File name of PROGRAM without directory nor suffix like .exe.
See `exec-suffixes'."
  (let ((name (file-name-nondirectory program)))
    (or (seq-some (lambda (suffix)
                    (and (not (equal suffix ""))
                         (string-suffix-p suffix name t)
                         (substring name 0 (- (length suffix)))))
                  exec-suffixes)
        name)))

(defun coq-prog-label (program)
  "Short name of the Rocq PROGRAM: its opam switch, or its file name.
The switch of ~/.opam/SWITCH/bin/PROGRAM (opam/SWITCH/bin/PROGRAM on
MS Windows), or the project of a local switch PROJECT/_opam/bin/PROGRAM."
  (let* ((bin (directory-file-name (or (file-name-directory program) "")))
         (prefix (file-name-directory bin))
         (prefix-name (and prefix (file-name-nondirectory
                                   (directory-file-name prefix))))
         (parent (and prefix (file-name-directory (directory-file-name prefix))))
         (parent-name (and parent (file-name-nondirectory
                                   (directory-file-name parent)))))
    (cond
     ((not (equal (file-name-nondirectory bin) "bin"))
      (coq-prog--name program))
     ((equal prefix-name "_opam") parent-name)
     ((member parent-name '(".opam" "opam")) prefix-name)
     (t (coq-prog--name program)))))

(defun coq-prog--truename (file)
  "True name of FILE on the host of `default-directory'."
  (coq-prog--local (file-truename (coq-prog--remote file))))

(defun coq-prog-file (program)
  "True name of the executable PROGRAM, or PROGRAM if not found.
On the host of `default-directory'."
  (let ((file (coq-prog-executable-find program)))
    (if file (coq-prog--truename file) program)))

(defun coq-prog-same-p (program1 program2)
  "Non-nil if the Rocq programs PROGRAM1 and PROGRAM2 are the same.
The same executable, even through other names.  Nil if one of them is
nil, like a Rocq not found."
  (and program1 program2
       (equal (coq-prog-file program1) (coq-prog-file program2))))

(defun coq-prog--found ()
  "Installations found on the host of `default-directory', see
`coq-prog-candidates'.  Cached by host."
  (let* ((host (coq-prog--host))
         (cached (assoc host coq-prog--candidates)))
    (if cached
        (cdr cached)
      (let ((found
             (append (coq-prog--opam-progs)
                     (let ((program (seq-some #'coq-prog-executable-find
                                              coq-prog--names)))
                       (and program
                            (list (cons (format "%s (exec-path)"
                                                (coq-prog-label program))
                                        program)))))))
        (push (cons host found) coq-prog--candidates)
        found))))

(defun coq-prog-candidates ()
  "Rocq programs that may check a project, a list of (LABEL . FILE).
Those designated during the session, those of the opam switches, the
one found in `exec-path'.  Each executable once.  On the host of
`default-directory', see \"Choosing Rocq\" in coq-system.el.  Cached,
see `coq-prog-rescan'."
  (let ((host (coq-prog--host))
        (seen nil))
    (seq-filter (lambda (candidate)
                  (let ((file (coq-prog--truename (cdr candidate))))
                    (unless (member file seen)
                      (push file seen))))
                (append (delq nil
                              (mapcar (lambda (file)
                                        (and (equal (file-remote-p file) host)
                                             (cons (abbreviate-file-name file)
                                                   (coq-prog--local file))))
                                      coq-prog--designated))
                        (coq-prog--found)))))

(defun coq-prog-rescan ()
  "Look again for the installations of Rocq, see `coq-prog-candidates'."
  (interactive)
  (setq coq-prog--candidates nil)
  (clrhash coq-prog--versions)
  (message "Coq: %d installations of Rocq found"
           (length (coq-prog-candidates))))

(defun coq-prog-version (program)
  "Version of the Rocq of PROGRAM, a string, or nil.
The one of the rocq or coqc program next to PROGRAM, a Rocq program or
another program of its installation.  Cached."
  (let* ((file (or (coq-prog-executable-find program) program))
         (key (cons (coq-prog--host) file))
         (cached (gethash key coq-prog--versions 'unknown)))
    (if (not (eq cached 'unknown))
        cached
      (puthash key
               (let ((bin (file-name-directory file)))
                 (seq-some
                  (lambda (name)
                    (let ((exe (and bin (coq-prog-executable-in (list name)
                                                                bin))))
                      (and exe
                           (let ((output (string-join
                                          (coq-prog-process-lines
                                           exe "--version")
                                          "\n")))
                             (and (string-match "version \\([0-9][^ \n]*\\)"
                                                output)
                                  (match-string 1 output))))))
                  '("rocq" "coqc")))
               coq-prog--versions))))

(defun coq-prog-describe (label program &optional suffix)
  "Name of the Rocq PROGRAM in menus: LABEL and its version.
SUFFIX, if non-nil, is a function returning a string to append, called
with PROGRAM: what a backend has to say about it."
  (let ((version (coq-prog-version program)))
    (concat (if version (format "%s (Rocq %s)" label version) label)
            (if suffix (funcall suffix program) ""))))

(defconst coq-prog--other "Other executable..."
  "Choice of `coq-prog-read' asking an executable.")

(defun coq-prog-read-executable (&optional check)
  "Ask a Rocq program, remember it for the session, return it.
CHECK, if non-nil, is a function called with the program before it is
remembered: it signals an error if the program cannot be used.  On the
host of `default-directory', without remote prefix."
  (let ((file (expand-file-name
               (read-file-name "Executable of rocq or coqtop: "
                               nil nil t nil #'file-executable-p))))
    (unless (and (file-executable-p file) (not (file-directory-p file)))
      (user-error "Coq: %s is not an executable" file))
    (unless (equal (file-remote-p file) (coq-prog--host))
      (user-error "Coq: %s is not on the host of %s" file default-directory))
    (when check (funcall check (coq-prog--local file)))
    (setq coq-prog--designated
          (cons file (delete file coq-prog--designated)))
    (coq-prog--local file)))

(defun coq-prog-read (prompt &optional current usable suffix check)
  "Ask a Rocq program with PROMPT, return it.
Among the candidates, see `coq-prog-candidates', or another executable.
CURRENT, a Rocq program, is the default.  USABLE, if non-nil, is a
predicate on programs: only the candidates satisfying it are offered.
SUFFIX completes their names, see `coq-prog-describe'.  CHECK checks
another executable, see `coq-prog-read-executable'."
  (let* ((candidates
          (mapcar (lambda (candidate)
                    (cons (coq-prog-describe (car candidate) (cdr candidate)
                                             suffix)
                          (cdr candidate)))
                  (seq-filter (lambda (candidate)
                                (or (not usable) (funcall usable (cdr candidate))))
                              (coq-prog-candidates))))
         (default (car (seq-find (lambda (candidate)
                                   (coq-prog-same-p (cdr candidate) current))
                                 candidates)))
         (choice (completing-read
                  prompt
                  (append (mapcar #'car candidates) (list coq-prog--other))
                  nil t nil nil default)))
    (if (equal choice coq-prog--other)
        (coq-prog-read-executable check)
      (cdr (assoc choice candidates)))))

(defconst coq-prog--personal-file ".dir-locals-2.el"
  "Personal file of directory variables, read after .dir-locals.el.
Meant not to be versioned, see `coq-prog-save'.  Emacs 26 or later.")

(defun coq-prog--project-directory (project)
  "Root directory of PROJECT, see `coq-project-id', or nil.
Nil for a file without project file, a project of its own."
  (and (directory-name-p project) project))

(defconst coq-prog--no-project-file
  "No project file (_CoqProject): its directory variables would apply to \
every Coq file below"
  "Why the Rocq of a file without project file is not saved.")

(defconst coq-prog--no-remote-dir-locals
  "Directory variables of remote files are not read, see \
`enable-remote-dir-locals'"
  "Why the Rocq of a remote project is not saved.")

(defun coq-prog--no-save (project)
  "Why the Rocq of PROJECT cannot be saved, a string, or nil.
See `coq-prog-save'."
  (cond
   ((not (coq-prog--project-directory project)) coq-prog--no-project-file)
   ((and (file-remote-p project) (not enable-remote-dir-locals))
    coq-prog--no-remote-dir-locals)))

(defun coq-prog--dir-locals-directory (dir)
  "Directory of the directory variables of the files of DIR, or nil.
Emacs reads those of the closest directory only."
  (let ((found (dir-locals-find-file (expand-file-name "_" dir))))
    (if (consp found) (car found) found)))

(defun coq-prog--read-settings (file)
  "The directory variables of FILE, a list, nil if FILE is absent or empty.
Signal a user error if FILE is not a list."
  (when (file-exists-p file)
    (with-temp-buffer
      (insert-file-contents file)
      (forward-comment (buffer-size))
      (unless (eobp)
        (let ((settings (condition-case nil
                            (let ((read-circle nil)) (read (current-buffer)))
                          (error 'invalid))))
          (if (listp settings)
              settings
            (user-error "Coq: %s is not a list of settings, not changed"
                        file)))))))

(defun coq-prog--git (dir &rest args)
  "Output lines of git with ARGS in DIR, or nil if git is absent or fails.
On the host of DIR."
  (let ((default-directory dir))
    (and (coq-prog-executable-find "git")
         (apply #'coq-prog-process-lines "git" args))))

(defun coq-prog--exclude-file (dir)
  "The personal exclusion file of the git repository of DIR, or nil.
Its info/exclude, not versioned, unlike .gitignore."
  (let ((exclude (car (coq-prog--git dir "rev-parse" "--git-path"
                                     "info/exclude"))))
    (and exclude
         (let ((default-directory dir))
           (if (file-name-absolute-p exclude)
               (coq-prog--remote exclude)
             (expand-file-name exclude dir))))))

(defun coq-prog--ignored-p (file)
  "Non-nil if git ignores FILE.  On the host of FILE."
  (let ((default-directory (file-name-directory file)))
    (and (coq-prog-executable-find "git")
         (eq 0 (ignore-errors
                 (process-file "git" nil nil nil "check-ignore" "-q"
                               (coq-prog--local file)))))))

(defun coq-prog--exclude (file)
  "Offer to exclude FILE, a personal file, from its git repository.
In the personal exclusion file, see `coq-prog--exclude-file', with all
the files of the same name.  Return non-nil if FILE is not versioned:
excluded, ignored, or out of any repository."
  (let* ((dir (file-name-directory file))
         (exclude (coq-prog--exclude-file dir))
         (name (file-name-nondirectory file)))
    (cond
     ((or (not exclude) (coq-prog--ignored-p file)) t)
     ((y-or-n-p (format "Coq: exclude %s from git in %s, not versioned? "
                        name (abbreviate-file-name exclude)))
      (make-directory (file-name-directory exclude) t)
      (with-temp-buffer
        (when (file-exists-p exclude)
          (insert-file-contents exclude)
          (goto-char (point-max))
          (unless (bolp) (insert "\n")))
        (insert name "\n")
        (write-region nil nil exclude nil 'silent))
      t))))

(defun coq-prog-save (program &optional project)
  "Save PROGRAM as the Rocq of PROJECT for the next sessions.
PROJECT defaults to the one of the current buffer, see `coq-project-id'.
Set `coq-prog-name' for `coq-mode' in the personal file of directory
variables .dir-locals-2.el of its root directory: meant not to be
versioned, for you only.  Not for a file without project file, a
project of its own: the file would apply to every Coq file below its
directory.  Emacs asks whether to apply it, since it runs a
program.  The other settings of the file are kept, not its comments.
Ask confirmation if the file hides the directory variables of a parent
directory: Emacs reads those of the closest directory only.  Offer to
exclude it from git in the personal exclusion file of the repository,
.git/info/exclude, unless git ignores it already.  Not for a remote
project, unless `enable-remote-dir-locals' is non-nil."
  (when (version< emacs-version "26")
    (user-error "Coq: Emacs 26 or later is needed to read %s"
                coq-prog--personal-file))
  (let* ((project (or project (coq-project-id)))
         (dir (let ((no-save (coq-prog--no-save project)))
                (when no-save
                  (user-error "Coq: %s not saved, %s"
                              (coq-project-name project)
                              (concat (downcase (substring no-save 0 1))
                                      (substring no-save 1))))
                project))
         (file (expand-file-name coq-prog--personal-file dir))
         (buffer (find-buffer-visiting file))
         (closest (coq-prog--dir-locals-directory dir))
         (settings (coq-prog--read-settings file))
         (mode (assq 'coq-mode settings)))
    (when (and buffer (buffer-modified-p buffer))
      (user-error "Coq: save or revert %s first" file))
    (when (and closest (not (file-equal-p closest dir))
               (not (yes-or-no-p
                     (format "Coq: the files of %s will no longer use the \
directory variables of %s.  Continue? "
                             (abbreviate-file-name dir)
                             (abbreviate-file-name closest)))))
      (user-error "Coq: Rocq not saved"))
    (setq settings
          (append (remq mode settings)
                  (list (cons 'coq-mode
                              (cons (cons 'coq-prog-name program)
                                    (seq-remove
                                     (lambda (setting)
                                       (eq (car-safe setting) 'coq-prog-name))
                                     (cdr mode)))))))
    (with-temp-file file
      (insert ";;; Personal directory variables  -*- no-byte-compile: t -*-\n"
              ";;; Not to be versioned, see (info \"(emacs) Directory Variables\")\n\n")
      (let ((print-length nil) (print-level nil))
        (pp settings (current-buffer))))
    (when buffer
      (with-current-buffer buffer (revert-buffer t t t)))
    (message "Coq: %s saved as the Rocq of %s in %s%s"
             (coq-prog-label program) (coq-project-name project)
             (abbreviate-file-name file)
             (if (coq-prog--exclude file)
                 ""
               ", personal: do not version it"))))

(defun coq-prog-menu-items (current action &optional usable suffix check
                                    no-save)
  "Menu items choosing a Rocq, one per candidate, then another one.
CURRENT is the Rocq program in use, selected.  ACTION is a function
called with the Rocq program chosen.  USABLE, SUFFIX and CHECK are like
in `coq-prog-read': the candidates not USABLE are inactive.  An item
saves CURRENT for the project of the current buffer, see
`coq-prog-save', unless NO-SAVE is non-nil: a string, why it is
inactive."
  (let ((project (coq-project-id)))
    (append
     (mapcar (lambda (candidate)
               (let ((program (cdr candidate)))
                 (vector (coq-prog-describe (car candidate) program suffix)
                         (lambda () (interactive) (funcall action program))
                         :style 'radio
                         :selected (coq-prog-same-p program current)
                         :active (or (not usable)
                                     (and (funcall usable program) t)))))
             (coq-prog-candidates))
     (list "---"
           (vector coq-prog--other
                   (lambda () (interactive)
                     (funcall action (coq-prog-read-executable check))))
           ["Look Again for Installations" coq-prog-rescan]
           "---"
           (vector "Save for the Project (personal)"
                   (lambda () (interactive) (coq-prog-save current project))
                   :active (and current (not no-save)
                                (not (coq-prog--no-save project)))
                   :help (or no-save (coq-prog--no-save project)
                             (format "Save it for the next sessions in %s, \
not to be versioned"
                                     coq-prog--personal-file)))))))

(defun coq-project-prog (&optional project)
  "Rocq program of PROJECT for the session, or nil.
PROJECT defaults to the one of the current buffer, see
`coq-project-id'.  See `coq-set-project-prog'."
  (gethash (or project (coq-project-id)) coq-prog--project-progs))

(defun coq-set-project-prog (project program)
  "Make PROGRAM the Rocq program of PROJECT for the session.
See `coq-project-id'.  Nil forgets the choice.  The backends do not
restart: see `coq-set-rocq' and `coq-eglot-set-rocq'."
  (if program
      (puthash project program coq-prog--project-progs)
    (remhash project coq-prog--project-progs)))

(defun coq-prog-of-project ()
  "Rocq program of the project of the current buffer, or nil if not found.
The one chosen for the session, see `coq-project-prog', or else
`coq-prog-name', or else the one found in `exec-path'.  An absolute
file name on the host of `default-directory', without remote prefix."
  (let ((program (or (coq-project-prog) coq-prog-name
                     (coq-autodetect-progname))))
    (and program (coq-prog-executable-find program))))

;; smie's parenthesis blinking is too slow, let us have the default one back
(add-hook 'coq-mode-hook
          (lambda ()
            (when (and (fboundp 'show-paren--default)
                       (boundp 'show-paren-data-function))
              (setq show-paren-data-function #'show-paren--default))))


(provide 'coq-system)

;;; coq-system.el ends here

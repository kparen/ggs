(uiop:define-package :ggs/common
    (:use #:cl)
  (:import-from #:serapeum #:eval-always)
  (:import-from #:cl-environments.cltl2 #:declaration-information)
  (:export #:defrw #:defrw* #:yield-rewrite
           #:do-match #:do-match* #:term #:equiv
           #:define-analysis #:make-or-test #:or-eql #:or-equal
           #:+inf-cost+ #:cost
           #:runtime-compile-warning))

(in-package :ggs/common)

(defmacro defrw (name &rest rule)
  "Define ruleset NAME consisting of a single RULE.

Equivalent to (DEFRW* NAME RULE), See DEFRW* for rule format."
  `(defrw* ,name ,rule))

(defun get-user-decls (env &optional (policies '(speed safety)))
  `((optimize ,@(remove-if-not (lambda (policy) (member (car policy) policies))
                               (declaration-information 'optimize env)))))

(defmacro defrw* (name &body rules &environment env)
  "Define ruleset NAME consisting of RULES.

Each RULE can be either:

- A symbol that names another ruleset. It will be included in NAME.

- A list of form (LHS RHS [:guard CONDITION]). This defines a rule that match
  LHS pattern and rewrite to RHS, if CONDITION evaluates to true.

- A list of form (LHS :eval BODY...). This defines a rule that match LHS pattern
  and evaluate BODY for each match. BODY may use YIELD-REWRITE to yield
  candidate rewrites, potentially multiple times.

The rule (lhs rhs :guard condition) is equivalent to the :EVAL rule
\(lhs :eval (when condition (yield-rewrite rhs)))."
  (let ((user-decls (get-user-decls env)))
    (labels ((canonicalize (rule)
               (cond ((symbolp rule) rule)
                     ((eql (cadr rule) :eval)
                      `(,(car rule)
                        (declare ,@user-decls)
                        (locally ,@(cddr rule))))
                     (t
                      (destructuring-bind (rhs &key (guard t)) (rest rule)
                        `(,(car rule)
                          (declare ,@user-decls)
                          (when ,guard (yield-rewrite ,rhs))))))))
      `(eval-always (setf (get ',name 'rules) ',(mapcar #'canonicalize rules))))))

(defmacro yield-rewrite (rhs)
  "Inside :EVAL rules, yield a candidate rewrite with RHS as template."
  (declare (ignore rhs))
  (error "YIELD-REWRITE must be used in :EVAL rules in `defrw' or `defrw*'."))

(defun context-error (offender)
  (error "~A can only be used inside `defrw', `defrw*' or `define-analysis'." offender))

(defmacro do-match* (subject &body clauses)
  "Match the term SUBJECT against CLAUSES, each of the form (PAT BODY...), and
evaluate BODY of every matching clause with the variables of PAT bound."
  (declare (ignore subject clauses))
  (context-error 'do-match*))

(defmacro do-match (subject pat &body body)
  "Equivalent to (DO-MATCH* SUBJECT (PAT BODY...))."
  (declare (ignore subject pat body))
  (context-error 'do-match))

(defmacro term (tmpl)
  "Construct a term with TMPL as template."
  (declare (ignore tmpl))
  (context-error 'term))

(defun equiv (x y)
  "Test if terms X and Y are known to be equivalent."
  (declare (ignore x y))
  (context-error 'equiv))

(defmacro get-analysis-data (name term)
  "What analysis accessor NAME expands to.

Backends should `macrolet' bind this placeholder inside `defrw', `defrw*' and `define-analysis'."
  (declare (ignore term))
  (context-error (format nil "Analysis accessor ~S" name)))

(defmacro define-analysis ((name &key merge bottom (type t)) &body clauses &environment env)
  "Define analysis NAME and a macro NAME that takes a single term argument and
returns its NAME analysis value. The macro can only be used inside `defrw',
`defrw*' or `define-analysis'.

MERGE should evaluate to a function that takes two arguments and return their
lattice merge, and BOTTOM should evaluate to the lattice bottom element.

Each CLAUSE should be of form (PAT BODY...). BODY should evaluates to the
analysis value for the term matching PAT. It's tolerated for such value to be
not of TYPE, as long as merging it with a value of TYPE produces a result of
TYPE."
  (let ((user-decls (get-user-decls env)))
    `(progn
       (defmacro ,name (term)
         ,(format nil "Return ~A analysis value for TERM.

Can only be used inside `defrw', `defrw*' or `define-analysis'."
                  name)
         `(get-analysis-data ,',name ,term))
       (eval-always
         (setf (get ',name 'analysis)
               (list #+nil :merge #+nil ,merge :merge-form ',merge :bottom ,bottom :type ',type
                     :clauses '(,@(mapcar (lambda (c) `(,(car c)
                                                        (declare ,@user-decls)
                                                        (locally ,@(cdr c))))
                                   clauses))))))))

(define-condition runtime-compile-warning (warning)
  ((form :initarg :form))
  (:report (lambda (c s)
             (format s "~@<Compiling at runtime, precompile it with ~S~:@>"
                     (slot-value c 'form)))))

;;; Convenient merge functions

(declaim (inline make-or-test or-eql or-equal))
(defun make-or-test (test)
  (lambda (x y)
    (if x (if y (if (funcall test x y) x (error "Conflicting values: ~S vs ~S" x y)) x) y)))

;; At least SBCL has no problem fully inline these...
(defun or-eql (x y)
  "Like OR, but check (EQL X Y) if they are both non-nil."
  (funcall (make-or-test #'eql) x y))

(defun or-equal (x y)
  "Like OR, but check (EQUAL X Y) if they are both non-nil."
  (funcall (make-or-test #'equal) x y))

(defconstant +inf-cost+ (expt 10 10))

(deftype cost ()
  "Value type for cost analyses expected by stochastic backend."
  `(integer 0 ,+inf-cost+))


(in-package :ggs/stochastic)

(defvar *cut-limit* #+sbcl 32 #-sbcl nil
        "Default maximum number of clauses to leave in one piece.")

(define-symbol-macro %cut-limit% nil)

(defmacro with-cut-here ((&rest spec &key variables macros wrappers state exit
                                       (limit *cut-limit*))
                         &body body)
  "Let `do-match*' forms in BODY cut their expansion into tiles of at most LIMIT
clauses, or no-op if LIMIT is NIL. A tile is compiled in a separate code
component, intended to workaround quadratic compile time in some CL
implementations such as SBCL.

Any local bindings that need to be reproduced in tiles must be specified here:

VARIABLES: passed to tiles with their declared type.

MACROS: bound again in tiles.

WRAPPERS: a list of additional wrapping forms, e.g.
\((LET ((FOO 1))) (FLET ((BAR (X) X)))).

STATE: a subset of VARIABLES that tiles may assign to. The new value is
arranged to be passed outside the tiles.

EXIT: a block that tiles may RETURN-FROM with a single value."
  (declare (ignore variables macros wrappers state exit))
  (if limit
      `(symbol-macrolet ((%cut-limit% ,limit))
         (macrolet ((cut-here (vars form &environment env)
                      (apply #'expand-cut vars form env ',spec)))
           ,@body))
      `(progn ,@body)))

(defun expand-cut (vars form env &rest spec &key variables macros wrappers state exit limit)
  "The expansion of (CUT-HERE VARS FORM) in ENV, inside (WITH-CUT-HERE SPEC ...)."
  (declare (ignore limit))
  (bind (((:flet type (var))
          (if-let (entry (assoc 'type (nth-value 2 (variable-information var env))))
            (cdr entry) t))
         (params (append variables vars))
         (new-state (mapcar #'gensym-1 state))
         ;; reproduce MACRO and SYMBOL-MACOS bindings
         (form `(macrolet ,(loop for name in macros
                                 collect `(,name (&whole form &rest args &environment env)
                                             (declare (ignore args))
                                             (funcall ,(macro-function name env) form env)))
                  ,(reduce (lambda (form wrapper) (append wrapper (list form))) wrappers
                           :initial-value `(with-cut-here ,spec ,form)))))
    (with-gensyms (piece exit-p value)
      `(multiple-value-bind (,@new-state ,exit-p ,value)
           (funcall
            (the function
                 (load-time-value
                  (lambda ,params
                    (declare #.*optimize-decl*
                             ,@(loop for var in params collect `(type ,(type var) ,var))
                             (ignorable ,@params))
                    ;; return STATE, whether FORM exited, and the value it exited with
                    (block ,piece
                      (let ((,value (block ,(or exit (gensym "EXIT"))
                                      ,form
                                      (return-from ,piece (values ,@state nil nil)))))
                        (values ,@state t ,value))))
                  t))
            ,@params)
         (declare (ignorable ,exit-p ,value))
         ,@(when exit `((when ,exit-p (return-from ,exit ,value))))
         (setq ,@(loop for var in state
                       for new in new-state
                       append `(,var (the ,(type var) ,new))))))))

(defun compute-cut-locations (form)
  "Return the subforms of FORM that can be cut, a function that takes their
replacements and returns FORM rebuilt, and for each subform the variables FORM
binds around it."
  (trivia:match form
    ((list* 'progn body)
     (values body (lambda (body) `(progn ,@body)) (mapcar (constantly nil) body)))
    ((list* '%do-match-1 category subject clauses)
     ;; one PROGN subform per clause body
     (values (mapcar (lambda (clause) `(progn ,@(cdr clause))) clauses)
             (lambda (bodies)
               `(%do-match-1 ,category ,subject
                  ,@(mapcar (lambda (clause body)
                              (cons (car clause)
                                    (if (eq (car body) 'progn) (cdr body) (list body))))
                            clauses bodies)))
             ;; a clause binds FSYM if it is a variable, and the arguments
             (mapcar (lambda (clause) (remove-if-not #'var-p (car clause))) clauses)))
    (_ (values nil (constantly form) nil))))

(defun form-weight (form memo)
  "MEMO is an EQ hash table of the weights of forms."
  (ensure-gethash
   form memo
   (trivia:match form
     ((list* 'progn rest) (reduce #'+ rest :key (rcurry #'form-weight memo)))
     ((list* '%do-match-1 _ _ clauses)
      (reduce #'+ clauses :key (lambda (clause)
                                 (reduce #'+ (cdr clause) :key (rcurry #'form-weight memo)))))
     (_ 1))))

(defun used-symbols (form &aux symbols)
  "Return the symbols in FORM. Of a (CUT-HERE VARS SUBFORM) in it only VARS
count so SUBFORM is not walked. This keeps overall linear time in `dismember'."
  (labels ((walk (form)
             (cond ((and (consp form) (eq (car form) 'cut-here)) (walk (cadr form)))
                   ((consp form) (walk (car form)) (walk (cdr form)))
                   ((symbolp form) (push form symbols)))))
    (walk form))
  symbols)

(defun dismember (form cut-limit scope)
  "Wrap subforms of FORM in (CUT-HERE VARS SUBFORM) until at most CUT-LIMIT clauses
are left outside, where VARS is the variables bound around SUBFORM that it uses.
SCOPE is the variables bound around FORM."
  (let ((memo (make-hash-table :test 'eq)))
    (labels ((process (form scope)
               "Return (REMAINING-WEIGHT DISMEMBERED-FORM)."
               (if (<= (form-weight form memo) cut-limit)
                   (list (form-weight form memo) form)
                   (bind (((:values subforms rebuilder bound) (compute-cut-locations form))
                          (scopes (mapcar (lambda (vars) (append vars scope)) bound))
                          (processed-subforms (mapcar #'process subforms scopes))
                          ;; SUBWEIGHTS is a list of (SUBFORM-WEIGHT . INDEX)
                          (subweights (sort (loop for i from 0
                                                  for (w) in processed-subforms
                                                  collect (cons w i))
                                            #'< :key #'car))
                          (weight 0))
                     (loop while subweights
                           while (<= (+ weight (caar subweights)) cut-limit)
                           do (incf weight (car (pop subweights))))
                     ;; FIXME: this may happen e.g. when a PROGN form has > 32
                     ;; immediate children and CUT-LIMIT = 32
                     (when-let (size (find-if (rcurry #'<= (floor cut-limit 8))
                                              (mapcar #'car subweights)))
                       (simple-style-warning "generated small tiles with size ~a, ~
ask GGS upstream to consider your workload" size))
                     (list weight
                           (funcall rebuilder
                                    (loop for i from 0
                                          for (_ subform) in processed-subforms
                                          for scope in scopes
                                          collect (if (member i subweights :key #'cdr)
                                                      `(cut-here
                                                        ,(remove-duplicates
                                                          (intersection scope (used-symbols subform)))
                                                        ,subform)
                                                      subform))))))))
      (second (process form scope)))))

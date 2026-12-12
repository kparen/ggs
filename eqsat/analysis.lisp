(in-package :ggs/eqsat)

(defun compute-analysis-clause (fsym clauses merge)
  `((,fsym)
    ,@(when (var-p fsym) `((declare (ignorable ,fsym))))
    ,@(mapcar
       (lambda (clause)
         (bind ((body (cdr clause))
                ((fsym-1 . args) (ensure-list (car clause))))
           (assert (eql fsym-1 fsym))
           (let ((n-args (length args))
                 (seq-var-pos (seq-var-pos args)))
             (labels ((process (remaining-args i)
                        (if remaining-args
                            `(do-match ,(case (if seq-var-pos (signum (- i seq-var-pos)) -1)
                                           (-1 `(enode-arg ,i top-enode))
                                           (0 `(variadic-slots-between
                                                ,i ,(- n-args i 1) +enode-args-offset+ top-enode))
                                           (1 `(variadic-slot-from-end ,(- n-args i 1) top-enode)))
                                 ,(car remaining-args)
                               ,(process (cdr remaining-args) (1+ i)))
                            `(setf result (funcall ,merge result (locally ,@body))))))
               `(when ,(if seq-var-pos
                           `(>= (enode-n-args top-enode) ,(1- n-args))
                           `(= (enode-n-args top-enode) ,n-args))
                  ,(process args 0))))))
       clauses)))

(defun compute-make-lambda (merge bottom type clauses)
  (bind (((:values var-clauses fsym-clauses) (partition #'var-p clauses :key #'car))
         (clauses-by-fsym (assort fsym-clauses :key (compose #'ensure-car #'car))))
    `(lambda (top-enode)
       (macrolet ((get-analysis-data (name enode)
                    `(the ,(getf (get-analysis name) :type)
                          (enode-analysis-data ',name ,enode))))
         (let ((result ,bottom))
           (declare (type ,type result))
           ,@(mapcar (lambda (clause)
                       `(let ((,(car clause) top-enode))
                          (declare (ignorable ,(car clause)))
                          (setf result (funcall ,merge result (locally ,@(cdr clause))))))
                     (nreverse var-clauses))
           (case/bind (enode-fsym top-enode)
             ,@(mapcar
                (lambda (clauses)
                  (compute-analysis-clause (ensure-car (caar clauses)) clauses merge))
                clauses-by-fsym))
           result)))))

(defparameter *compiled-makes* (make-hash-table :test 'equal))

(defun compiled-analysis (name)
  (bind (((:plist merge-form bottom clauses type) (get-analysis name))
         (merge (eval merge-form)))
    (make-analysis-info
     :name name :merge merge :bottom bottom
     :make (ensure-gethash (list merge bottom type clauses) *compiled-makes*
                           (compile nil (compute-make-lambda merge bottom type clauses))))))

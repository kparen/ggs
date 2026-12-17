(in-package :ggs/stochastic)

(defun expand-analysis (analysis category subject)
  ;; MERGE-FORM rather than MERGE's value: the value (a function object) can't
  ;; be dumped by PRECOMPILE-STOCHASTIC-RULE-SET, and the form lets it inline.
  (bind (((:plist merge-form bottom type clauses) analysis))
    `(let ((result ',bottom))
       (declare (type ,type result))
       ;; `with-cut-here' around rule bodies does not know RESULT, so don't cut
       (symbol-macrolet ((%cut-limit% nil))
         (%do-match* ,category ,subject
           ,@(mapcar (lambda (clause)
                       `(,(car clause)
                         (setf result (funcall ,merge-form result (locally ,@(cdr clause))))))
                     clauses)))
       result)))

(defun expand-analysis-access (name analyses-alist subject env)
  (let ((index (or (position name analyses-alist :key #'car)
                   (error "Analysis ~S not present." name)))
        (analysis (assoc-value analyses-alist name)))
    (if (expand-to-term-form-p subject env)
        (expand-analysis analysis t subject)
        `(the ,(getf analysis :type)
              (if (rose-node-p ,subject)
                  (svref ,subject (+ +rose-node-args-offset+ ,index))
                  ,(expand-analysis analysis 'constant subject))))))

(defun check-cost-analysis (cost analyses-alist)
  (let ((type (getf (assoc-value analyses-alist cost) :type)))
    (unless (subtypep type 'cost)
      (warn 'simple-style-warning
            :format-control "Cost analysis ~S has :TYPE ~S, which is not a subtype of COST."
            :format-arguments (list cost type)))))

(defun compute-analyses-lambda (cost analyses-alist)
  (check-cost-analysis cost analyses-alist)

  `(compute-analyses
    (lambda (subject)
      (declare #.*optimize-decl*)
      ;; LABELS so that nodes built while computing analyses can call
      ;; `compute-analyses' itself
      (labels ((compute-analyses (subject)
                 (declare (rose-node subject))
                 (with-stubs (,analyses-alist)
                   (setf ,@(loop for (_ . analysis) in analyses-alist
                                 for i from 0
                                 append
                                 `((svref subject (+ +rose-node-args-offset+ ,i))
                                   ,(expand-analysis analysis 'compound 'subject))))
                   subject)))
        (compute-analyses subject)))

    get-cost
    (lambda (node)
      (declare #.*optimize-decl*)
      (with-stubs (,analyses-alist)
        ,(expand-analysis-access cost analyses-alist 'node nil)))))

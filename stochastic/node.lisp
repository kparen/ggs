(in-package :ggs/stochastic)

(eval-always (defparameter *optimize-decl* '(optimize speed (safety 0))))

(define-variadic-structure rose-node
  "N-REWRITES = -1 means the rose tree data hasn't been computed for
 this node."
  (weight 0.0 :type single-float)
  (n-rewrites -1 :type fixnum)
  (fsym)
  (arg))

(deftype compute-analyses-fn ()
  `(function (rose-node) rose-node))

(deftype compute-weights-fn ()
  `(function (rose-node compute-analyses-fn fixnum) rose-node))

(deftype rewrite-fn (type)
  `(function (t ,type compute-analyses-fn compute-weights-fn fixnum) t))

(defun term-node (term compute-analyses offset)
  (memo-labels ((process (term)
                  (cond ((atom term) term)
                        ((null (cdr term)) (car term))
                        (t (funcall compute-analyses
                                    (make-rose-node :offset offset
                                                    :fsym (car term)
                                                    :args (mapcar #'process (cdr term))))))))
    (process term)))

(defun node-term (term offset)
  (memo-labels ((process (term)
                  (if (rose-node-p term)
                      (cons (rose-node-fsym term)
                            (map-variadic-slots #'process offset term))
                      term)))
    (process term)))

(declaim (inline node-replace-arg))
(-> node-replace-arg ( rose-node fixnum t compute-analyses-fn compute-weights-fn fixnum fixnum)
    rose-node)
(defun node-replace-arg (node i new-arg compute-analyses compute-weights beta-constant offset)
  (declare #.*optimize-decl*)
  (let* ((n (length node))
         (new-node (make-array n))
         (i-1 (+ i offset)))
    ;; `compute-weights' fill in rose node data unconditionally,
    ;; so no need to reset `n-rewrites' to -1
    (setf (rose-node-fsym new-node) (rose-node-fsym node))
    (loop for j of-type fixnum from offset below n
          for old-arg = (svref node j)
          do (setf (svref new-node j) (if (= i-1 j) new-arg old-arg)))
    (funcall compute-weights (funcall compute-analyses new-node) compute-analyses beta-constant)))

(declaim (inline maybe-compute-weights))
(-> maybe-compute-weights ( t compute-analyses-fn compute-weights-fn fixnum) t)
(defun maybe-compute-weights (node compute-analyses compute-weights beta-constant)
  (declare #.*optimize-decl*)
  (if (and (rose-node-p node) (minusp (rose-node-n-rewrites node)))
      (funcall compute-weights node compute-analyses beta-constant)
      node))

(defmacro def-search-rewrite (name accessor type)
  `(progn
     (-> ,name ( rose-node fixnum ,type
                (rewrite-fn ,type) compute-analyses-fn compute-weights-fn fixnum)
         t)
     (defun ,name (node offset value rewrite-fn compute-analyses compute-weights beta-constant)
       (labels ((process (node value)
                  (declare #.*optimize-decl*
                           (type rose-node node)
                           (type ,type value))
                  (do-variadic-slots ((arg i) offset node)
                    (when (rose-node-p arg)
                      (let ((a-value (,accessor arg)))
                        (if (<= a-value value)
                            (decf value a-value)
                            (return-from process
                              (node-replace-arg node i (process arg value) compute-analyses
                                                compute-weights beta-constant offset))))))
                  (return-from process
                    (funcall rewrite-fn node value compute-analyses compute-weights beta-constant))))
         (process node value)))))

(declaim (inline search-rewrite-n-rewrites search-rewrite-weight))
(def-search-rewrite search-rewrite-n-rewrites rose-node-n-rewrites fixnum)
(def-search-rewrite search-rewrite-weight rose-node-weight single-float)

(defun node-equal (x y offset)
  (labels ((process (x y)
             (cond
               ((eq x y) t)
               ((and (not (rose-node-p x)) (not (rose-node-p y))) (eql x y))
               ((and (rose-node-p x) (rose-node-p y))
                (unless (= (length x) (length y))
                  (return-from process nil))
                (unless (eql (rose-node-fsym x) (rose-node-fsym y))
                  (return-from process nil))
                (loop for i from offset below (length x)
                      always (process (svref x i) (svref y i)))))))
    (process x y)))

(declaim (inline seq-equal))
(defun seq-equal (xs ys offset)
  (declare (type list xs ys))
  (and (= (length xs) (length ys))
       (every (lambda (x y) (node-equal x y offset)) xs ys)))

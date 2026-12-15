(uiop:define-package :ggs/eqsat/tests/prune
    (:use #:cl #:ggs/eqsat #:alexandria)
  (:import-from #:fiveam #:def-suite* #:def-test #:is #:signals))

(in-package :ggs/eqsat/tests/prune)

(def-suite* :prune :in :ggs/eqsat)

(defrw commute-add (+ ?a ?b) (+ ?b ?a))
(defrw assoc-add (+ ?a (+ ?b ?c)) (+ (+ ?a ?b) ?c))
(defrw -add-0 ?a (+ ?a 0))
(defrw* const-fold
  ((+ (?a) (?b)) :eval
   (when (and (numberp ?a) (numberp ?b))
     (let ((?n (+ ?a ?b)))
       (yield-rewrite (?n))))))

(define-analysis (ast-size :merge #'min :bottom +inf-cost+ :type cost)
  ((?f ?x ?y) (+ 1 (ast-size ?x) (ast-size ?y)))
  ((?f ?x) (+ 1 (ast-size ?x)))
  ((?f) 1))

(defun sizes ()
  (list (egraph-n-enodes *egraph*) (egraph-n-eclasses *egraph*)))

(defun saturate (rules &rest options)
  (loop repeat 30
          thereis (apply #'run-rewrites rules options)
        do (check-egraph)))

(def-test gc ()
  (let* ((*egraph* (make-egraph :analyses 'ast-size))
         (a (term-enode '(+ x (* y 0))))
         (b (term-enode '(- z x))))
    (egraph-rebuild)
    (is (equal '(7 7) (sizes)))
    (egraph-gc (list a b))
    (is (equal '(7 7) (sizes)))
    (egraph-gc a)
    (check-egraph)
    (is (equal '(5 5) (sizes)))
    (is (equal '(+ x (* y 0)) (greedy-extract a 'ast-size)))
    ;; Deleted terms can be added again, and share what is left
    (setf b (term-enode '(- z x)))
    (egraph-rebuild)
    (check-egraph)
    (is (equal '(7 7) (sizes)))
    (is (equal '(- z x) (greedy-extract b 'ast-size)))))

(def-test gc-needs-rebuild ()
  (let* ((*egraph* (make-egraph :analyses 'ast-size))
         (a (term-enode '(+ x y))))
    (signals error (egraph-gc a))))

(def-test gc-cyclic ()
  (let* ((*egraph* (make-egraph :analyses 'ast-size))
         (a (term-enode 'a))
         (b (term-enode 'b)))
    (egraph-rebuild)
    (is (saturate '-add-0))
    ;; a = (+ a 0), 0 = (+ 0 0), and the same for b
    (is (equal '(6 3) (sizes)))
    (egraph-gc a)
    (check-egraph)
    (is (equal '(4 2) (sizes)))
    (egraph-prune a 'ast-size (constantly 1))
    (check-egraph)
    (is (equal '(1 1) (sizes)))
    (is (equal 'a (greedy-extract a 'ast-size)))
    (is (not (eq (enode-find a) (enode-find b))))))

;; `egraph-rebuild' with PRUNE-CONSTANT drops enodes from node lists but not
;; from the hash cons. They must not keep anything alive.
(def-test gc-pruned-constant ()
  (let* ((*egraph* (make-egraph :analyses 'ast-size))
         (a (term-enode '(+ 2 (+ 3 5)))))
    (egraph-rebuild)
    (is (saturate 'const-fold :prune-constant #'numberp))
    (egraph-gc a)
    (check-egraph)
    (is (equal '(1 1) (sizes)))
    (is (equal 10 (greedy-extract a 'ast-size)))))

(def-test prune-depth ()
  (let* ((*egraph* (make-egraph :analyses 'ast-size))
         (root (term-enode '(f a)))                  ; cost 2
         (calls nil))
    (enode-merge root (term-enode '(g (g b))))       ; cost 3
    (enode-merge root (term-enode '(h b (h c c))))   ; cost 5
    (enode-merge (term-enode 'a) (term-enode '(p q)))
    (egraph-rebuild)
    (is (equal '(10 7) (sizes)))
    (egraph-prune root 'ast-size
                  (lambda (depth n-enodes)
                    (push (list depth n-enodes) calls)
                    (if (zerop depth) 2 1)))
    (check-egraph)
    ;; Left: (f a), (g (g b)), a, (g b), b
    (is (equal '(5 4) (sizes)))
    (is (equal '(f g) (sort (mapcar #'enode-fsym (list-enodes root)) #'string<)))
    (is (equal '(a) (mapcar #'enode-fsym (list-enodes (term-enode 'a)))))
    (is (equal '(5 4) (sizes)))
    ;; b was at depth 1 through the (h b ...) enode, which is deleted. It is
    ;; now at depth 2 through (g (g b)).
    (is (equal '((0 3) (1 1) (1 2) (2 1))
               (sort calls (lambda (x y)
                             (or (< (car x) (car y))
                                 (and (= (car x) (car y)) (< (cadr x) (cadr y))))))))
    (is (equal '((f a) 2) (multiple-value-list (greedy-extract root 'ast-size))))))

(def-test prune-keep-is-clamped ()
  (let* ((*egraph* (make-egraph :analyses 'ast-size))
         (root (term-enode '(f a))))
    (enode-merge root (term-enode '(g (g b))))
    (enode-merge root (term-enode '(h b (h c c))))
    (egraph-rebuild)
    (egraph-prune root 'ast-size (constantly 100))
    (check-egraph)
    (is (equal '(8 6) (sizes)))
    ;; 3 * 0.4 rounds up to 2
    (egraph-prune root 'ast-size (lambda (depth n-enodes)
                                   (declare (ignore depth))
                                   (* 0.4 n-enodes)))
    (check-egraph)
    (is (equal '(5 4) (sizes)))
    (egraph-prune root 'ast-size (constantly 0))
    (check-egraph)
    (is (equal '(2 2) (sizes)))
    (is (equal '(f a) (greedy-extract root 'ast-size)))))

(def-test prune-then-saturate ()
  (let* ((*egraph* (make-egraph :analyses 'ast-size))
         (root (term-enode '(+ 0 (+ 1 (+ 2 (+ 3 (+ 4 (+ 5 (+ 6 7)))))))))
         (rules '(commute-add assoc-add)))
    (egraph-rebuild)
    (is (saturate rules))
    (is (equal '(6058 255) (sizes)))
    ;; Keep half of the root eclass, a quarter of the eclasses below, etc.
    (egraph-prune root 'ast-size (lambda (depth n-enodes)
                                   (/ n-enodes (expt 2 (1+ depth)))))
    (check-egraph)
    (is (< (egraph-n-enodes *egraph*) 6058))
    (is (= 15 (nth-value 1 (greedy-extract root 'ast-size))))
    (is (saturate rules))
    (is (equal '(6058 255) (sizes)))
    ;; Top-1 leaves exactly one term
    (let ((term (greedy-extract root 'ast-size)))
      (egraph-prune root 'ast-size (constantly 1))
      (check-egraph)
      (is (equal '(15 15) (sizes)))
      (is (equal term (greedy-extract root 'ast-size))))
    (is (saturate rules))
    (is (equal '(6058 255) (sizes)))))

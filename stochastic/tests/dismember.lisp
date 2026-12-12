(in-package :ggs/stochastic/tests)

;;; `dismember' cuts the decision tree of `%do-match*' into tiles.  Check the
;;; tiling on hand-built trees, and that a search behaves the same however its
;;; rule set is cut.

(def-suite* :stochastic-dismember :in :ggs/stochastic)

(defun match-tree (depth fanout scope)
  "A %DO-MATCH-1 form on the first variable of SCOPE with FANOUT clauses, nested
DEPTH deep. Each clause binds two variables and holds one leaf, which uses the
first of them twice and the last variable of SCOPE."
  `(ggs/stochastic::%do-match-1 t ,(first scope)
     ,@(loop repeat fanout
             collect (let* ((vars (list (gensym "?X") (gensym "?Y")))
                            (scope (append vars scope)))
                       `((f ,@vars)
                         (use ,(first vars) ,(first vars) ,(lastcar scope))
                         ,@(when (> depth 1)
                             (list (match-tree (1- depth) fanout scope))))))))

(defun strip-cuts (form)
  "FORM with every (CUT-HERE VARS SUBFORM) replaced by SUBFORM."
  (cond ((atom form) form)
        ((eq (car form) 'ggs/stochastic::cut-here) (strip-cuts (third form)))
        (t (mapcar #'strip-cuts form))))

(defun atoms (form)
  "The atoms of FORM in order, except PROGN: a cut clause body gains one."
  (remove 'progn (flatten form)))

(defun check-tiles (form limit scope)
  "Check each tile of FORM has at most LIMIT clauses, and each CUT-HERE in it
lists exactly the variables of the scope around it that its subform uses.
Return the number of tiles."
  (let ((n-tiles 0))
    (labels ((tile (form scope)
               (incf n-tiles)
               (let ((weight (weight form scope)))
                 (is (<= weight limit) "a tile has ~a clauses, the limit is ~a" weight limit)))
             (weight (form scope)
               "The number of clauses in FORM outside any CUT-HERE."
               (trivia:match form
                 ((list* 'progn body)
                  (reduce #'+ body :key (rcurry #'weight scope)))
                 ((list* 'ggs/stochastic::%do-match-1 _ _ clauses)
                  (loop for (pattern . body) in clauses
                        sum (weight `(progn ,@body) (append (cdr pattern) scope))))
                 ((list 'ggs/stochastic::cut-here vars subform)
                  (let ((used (intersection scope (flatten (strip-cuts subform)))))
                    (is (set-equal used vars) "cut with ~a, but its form uses ~a" vars used)
                    (is (= (length vars) (length (remove-duplicates vars)))
                        "duplicates in ~a" vars))
                  (tile subform scope)
                  0)
                 (_ 1))))
      (tile form scope))
    n-tiles))

(def-test under-limit-is-unchanged ()
  (let ((form `(progn ,(match-tree 2 3 '(s)))))
    (is (eq form (ggs/stochastic::dismember form 12 '(s))))))

(def-test tiles ()
  ;; 39 clauses
  (let ((form `(progn ,(match-tree 3 3 '(s)))))
    (dolist (limit '(1 2 3 5 13 38))
      (let ((cut (ggs/stochastic::dismember form limit '(s))))
        (is (equal (atoms form) (atoms (strip-cuts cut))))
        (is (< 1 (check-tiles cut limit '(s))))))))

(def-test long-scope ()
  ;; `intersection' may keep duplicates when its arguments are long
  (let* ((scope (cons 's (loop repeat 40 collect (gensym "?V"))))
         (form `(progn ,(match-tree 2 4 scope))))
    (check-tiles (ggs/stochastic::dismember form 4 scope) 4 scope)))

;;; Cutting keeps the order of evaluation, so a search makes the same random
;;; choices whatever the limit.

(defrw* tiled
  ((+ ?a 0) ?a)
  ((+ 0 ?a) ?a)
  ((+ ?a ?b) (+ ?b ?a))
  ((+ (+ ?a ?b) ?c) (+ ?a (+ ?b ?c)))
  ((+ ?a (+ ?b ?c)) (+ (+ ?a ?b) ?c))
  ((+ (- ?a) ?a) 0)
  ((* ?a 1) ?a)
  ((* ?a 0) 0)
  ((* ?a ?b) (* ?b ?a))
  ((* (* ?a ?b) ?c) (* ?a (* ?b ?c)))
  ((* ?a (+ ?b ?c)) (+ (* ?a ?b) (* ?a ?c)))
  ((+ (* ?a ?b) (* ?a ?c)) (* ?a (+ ?b ?c)))
  ((- (- ?a)) ?a)
  ((- 0) 0))

(defun search-with-cut-limit (limit)
  "Compile TILED afresh with cut limit LIMIT and search with it. Return the
term, its cost and the number of accepted steps."
  (let ((ggs/stochastic::*cut-limit* limit)
        (ggs/stochastic::*compiled-rule-sets* (make-hash-table :test 'equal)))
    (multiple-value-bind (term cost plist)
        (search* '(+ (* x (+ y 0)) (+ (* x (- y)) (* (- (- z)) 1))) 'tiled 'size)
      (list term cost (getf plist :n-accepted)))))

(def-test search-is-the-same-when-cut ()
  (let ((uncut (search-with-cut-limit nil)))
    (is (< (second uncut) 14))
    (dolist (limit '(1 2 4))
      (is (equal uncut (search-with-cut-limit limit))))))

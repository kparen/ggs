(in-package :ggs/eqsat)

(defun retain-selected-enodes (enode select)
  "Shrink `*egraph*' to the enodes chosen by SELECT.

Traverse eclasses breadth-first from the eclasses of ENODE (an enode or a list
of enodes). For each eclass reached, (funcall SELECT ECLASS DEPTH) should return
the list of its enodes to keep, and the arguments of these are reached next.
DEPTH is the distance from ENODE, counting only the enodes that are kept.
Everything else, including every eclass that is not reached, is deleted."
  (let ((g *egraph*)
        (reached (make-hash-table))     ; set of reached eclasses
        (kept (make-hash-table))        ; set of kept enodes
        (selections nil)                ; list of (eclass . kept enodes)
        (frontier nil))
    (assert (not (or (egraph-work-list g) (egraph-analysis-work-list g))) ()
            "`*egraph*' has pending updates, call `egraph-rebuild' first.")
    (flet ((reach (enode)
             (let ((class (enode-find enode)))
               (unless (gethash class reached)
                 (setf (gethash class reached) t)
                 (push class frontier)))))
      (mapc #'reach (ensure-list enode))
      (loop for depth from 0
            while frontier
            do (dolist (class (nreverse (shiftf frontier nil)))
                 (let ((nodes (funcall select class depth)))
                   (push (cons class nodes) selections)
                   (dolist (node nodes)
                     (setf (gethash node kept) t)
                     (do-enode-args (arg node) (reach arg)))))))
    ;; Mutate only now, so that an error in SELECT leaves `*egraph*' intact.
    ;; This also deletes the enodes that `egraph-rebuild' with PRUNE-CONSTANT
    ;; left in the hash cons but on no node list.
    (let ((dead nil))
      (map-hash-cons (lambda (node)
                       (unless (gethash node kept) (push node dead)))
                     (egraph-hash-cons g))
      (dolist (node dead)
        (hash-cons-rem node (egraph-hash-cons g))))
    (loop for (class . nodes) in selections
          for info = (enode-class-info class)
          do (setf (eclass-info-nodes info) nodes
                   (eclass-info-parents info)
                   (delete-if-not (lambda (parent) (gethash parent kept))
                                  (eclass-info-parents info))
                   (eclass-info-n-parents info) (length (eclass-info-parents info))))
    ;; Nothing is pending, so this only recomputes the eclass list and the
    ;; fsym indexes from the hash cons and the node lists.
    (egraph-rebuild)
    nil))

(defun egraph-gc (enode)
  "Delete from `*egraph*' every eclass that is unreachable from ENODE (an enode or
a list of enodes).

Must be called after `egraph-rebuild'. Enodes of deleted eclasses must not be
used afterwards. Enodes of the remaining eclasses stay valid."
  (retain-selected-enodes
   enode
   (lambda (class depth)
     (declare (ignore depth))
     (list-enodes class))))

(defun egraph-prune (enode cost-analysis keep)
  "Keep only the cheapest enodes of each eclass of `*egraph*' reachable from
ENODE (an enode or a list of enodes), and delete everything else like
`egraph-gc'.

An eclass at distance DEPTH from ENODE that has N-ENODES enodes keeps its
(funcall KEEP DEPTH N-ENODES) cheapest enodes according to COST-ANALYSIS. The
result of KEEP is rounded up, and at least 1, so `greedy-extract' gives the same
term and cost before and after. DEPTH is 0 for the eclasses of ENODE, and
otherwise the shortest distance over the enodes that are kept.

Must be called after `egraph-rebuild'. Analysis values are not recomputed."
  (let ((analysis-make (analysis-info-make (compiled-analysis cost-analysis))))
    (retain-selected-enodes
     enode
     (lambda (class depth)
       (let* ((nodes (list-enodes class))
              (n (length nodes))
              (k (max 1 (ceiling (funcall keep depth n)))))
         (if (>= k n)
             nodes
             (let ((by-cost (mapcar (lambda (node)
                                      (cons (funcall analysis-make node) node))
                                    nodes)))
               ;; Stable, so that the enode `greedy-select' picks comes first
               (mapcar #'cdr (subseq (stable-sort by-cost #'< :key #'car) 0 k)))))))))

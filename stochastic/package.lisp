(uiop:define-package :ggs/stochastic
    (:use #:cl #:alexandria #:ggs/util #:ggs/common)
  (:import-from #:serapeum #:eval-always #:collecting #:partition #:assort
                #:lret #:defvar-unbound #:with-collectors #:-> #:unsplice)
  (:import-from #:metabang-bind #:bind)
  (:import-from #:cl-environments.cltl2 #:variable-information)
  (:reexport #:ggs/common)
  (:export #:stochastic-search #:precompile-stochastic-rule-set))

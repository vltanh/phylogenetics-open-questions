import SoftwiredCounting.Paths
import SoftwiredCounting.Structure
import SoftwiredCounting.Contraction
import SoftwiredCounting.Counting
import SoftwiredCounting.Reduction

/-!
Main source-reviewed targets:

* `SoftwiredCounting.reaches_iff_desc`: literal switched paths.
* `SoftwiredCounting.properClusters_eq_image`: complete classification with no duplicate codes.
* `SoftwiredCounting.exact_cluster_count`: the exact proper softwired-cluster count.
* `SoftwiredCounting.cluster_count_recovers_independent_sets`: one-query extraction.

Complexity-class foundations (the classical #P-hardness of #IndependentSet and the
published polynomial cluster-containment algorithm for tree-child networks) are
cited in the manuscript, not hidden as additional Lean axioms.
-/

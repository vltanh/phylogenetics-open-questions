# Proof guide

The [manuscript](paper.tex), [statement map](theorem-map.tsv) and [target map](../checks/target-map.json) connect numbered claims to the [Challenge](../lean/palomar/RobustOrientations/Challenge.lean) and [Solution](../lean/palomar/RobustOrientations/Solution.lean). The proof namespace is `RobustOrientations`.

## Graph model and reversal semantics

[Defs](../lean/RobustOrientations/Defs.lean) indexes edges by an arbitrary type. Its endpoint order fixes the meaning of the Boolean orientation bit. A `false` bit directs the edge left to right. `Graph.Simple` forbids loops and unordered duplicate pairs. `Bipolar` expresses the incidence conditions for prescribed distinct terminals. `ST` adds the existence of a rational topological numbering. [Semantics](../lean/RobustOrientations/Semantics.lean) identifies this rank condition with absence of a positive directed closed walk for finite vertex sets.

A `Finset` of flipped edges makes the reversals simultaneous and distinct. `ExactlyRobust` uses equality of cardinalities and `Robust` uses an upper bound. Only a rank is required after a flip. [BudgetDefs](../lean/RobustOrientations/BudgetDefs.lean) defines `Nontransitive` using reachability with the specified edge omitted. [Alternative](../lean/RobustOrientations/Alternative.lean) proves the single-reversal criterion by translating ranks on a reachable set.

## Subdivision

* [Subdivision](../lean/RobustOrientations/Subdivision.lean) and [Bipolar](../lean/RobustOrientations/Bipolar.lean) prove incidence, coherence for prescribed old terminals and preservation of the terminal conditions. Path length is `n + 1` and the new internal labels are indexed by `Fin n`.
* [Path](../lean/RobustOrientations/Path.lean) and [Rank](../lean/RobustOrientations/Rank.lean) characterize endpoint constraints. Strict inequalities compose along a directed path, with negated heights for the opposite direction. A mixed path permits arbitrary endpoint heights by interpolation.
* [Main](../lean/RobustOrientations/Main.lean) proves the bounded scaling law and exact test at one full path length. [Complete](../lean/RobustOrientations/Complete.lean) treats every exact budget. For a positive remainder, `Spare` quantifies over each base flip set of the quotient size and each unflipped edge to omit, with no obligation when no such pair exists.
* [Padding](../lean/RobustOrientations/Padding.lean) merges ranks by a pointwise maximum. At least $v+k$ edges suffice to identify exact and bounded tests of size $k$ on the base. The remainder law uses the strict inequality $m>v+k$ to find omitted edges with a common tail.
* [Size](../lean/RobustOrientations/Size.lean) and [Shape](../lean/RobustOrientations/Shape.lean) prove simplicity, size, degrees, bipartite coloring for even lengths and the cubic edge surplus. [Reduction](../lean/RobustOrientations/Reduction.lean) gives the bijection and a single theorem `even_reduction` combining the restricted target class with the decision equivalence.

## Testing an orientation

[WalkDefs](../lean/RobustOrientations/WalkDefs.lean) represents traversal counts by `Bool → ℕ`. Here `true` counts steps against the orientation, independently of the bit encoding the endpoints. An `Obstruction` singles out a closing edge and excludes it from a return walk. [Trim](../lean/RobustOrientations/Trim.lean) selects compatible directions on disjoint sets, preserving reachability within the counts even if the original walk repeats edges in opposite directions. [Obstruction](../lean/RobustOrientations/Obstruction.lean) completes the selected sets to a flip set and recovers a bounded witness from a closed walk. `test_exact` assumes $q\le m$. For $q>m$ the universal test is vacuous. `test_robust` allows arbitrary $q$.

The [audit](../lean/scripts/Audit.lean) checks declarations and records dependencies between proof targets. The [route check](../checks/check_routes.py) compares these to numbered proof references. The external source problem, time and encoding arguments, Python implementation and NP-completeness deductions lie outside Lean. See [local verification](../SUBMISSION.md).

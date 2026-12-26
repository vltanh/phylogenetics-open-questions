# Statement map and honest proof boundary

| Paper statement | Lean target / source | Status |
|---|---|---|
| Theorem 3.1 lower bound from covered = centers + singly selected cherries | `TreeCover.budget_lower` | Compiled and axiom-audited |
| Theorem 3.1 constructive optimal budget | `TreeCover.budget_feasible` | Compiled and axiom-audited |
| Theorem 3.1 exact optimal cardinality | `TreeCover.budget_sharp` | Compiled and axiom-audited |
| Lemma 2.1 cross-subtree farthest uncovered test | `TreeCover.cross_remains_iff` | Compiled and axiom-audited |
| Lemma 2.1 maximal unresolved leaf stays maximal | `TreeCover.cross_farthest_witness` | Compiled and axiom-audited |

**Paper-only boundaries:** (i) deriving the arithmetic matching variables
from actual binary phylogenetic trees and cherry sets; (ii) proving
edge-split distances and leaf parent separation; (iii) connecting the
cross-remains lemma to the full exact DP invariant, its optimum-count
backtracking and polynomial complexity; (iv) known cherry distributions;
(v) Yule branching root-split law and suppression calculation;
(vi) exact-rational implementation and its exhaustive checks.

No Lean theorem assumes the desired numerical budget as a hypothesis.
The cross-remains theorem assumes explicitly the maximum/minimum
attainment and bounding properties for child-distance sets, **not**
the merge conclusion. The interface is sufficiently general to cover
real weighted trees and partial unresolved sets.

`Challenge.lean` contains five intentional holes; the independent
`Solution.lean` copies actual supporting definitions and proofs and
imports only Mathlib. The pinned Lean build and standard axiom audit passed for the Solution.

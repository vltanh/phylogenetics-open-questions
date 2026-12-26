# Balanced NNI verification

## Question and scope

[Bordewich et al., pp. 110–111 and 116](https://doi.org/10.1109/TCBB.2008.37) and [Pardi, §6.8](https://www.ebi.ac.uk/drupal_legacy_assets/shared/documents/phdtheses/fabiopardithesis.pdf#page=140) ask about arbitrary starts. [Desper and Gascuel, Theorem 2 and Appendix 3](https://doi.org/10.1093/molbev/msh049) establish global optimality and discuss descent for single splits. [Bordewich and Mihaescu, Theorem 3.2(1)](https://doi.org/10.1109/TCBB.2013.39) give shared-split preservation. Their FastME corollary uses a GreedyBME start.

The degree condition covers all starts through twelve leaves. Larger disagreements remain open. The sixteen-leaf pair limits the guaranteed gain but has strict improvements. For fixed taxa, entrywise consistency of the distance estimates implies statistical consistency whenever the initial consensus degree is at most twelve with probability tending to one. This condition permits a data-dependent start. Arbitrary starts with unbounded disagreement remain open.

## Formal statements

Lean proves the positive-length alternative, shared-split preservation, exact lifting, termination and the unrestricted equivalence in the split model. Quantitative descent and recovery assume Table d. Lean proves equivalence to the finite list condition. The traversal for d = 12, the sixteen-leaf calculation, the graph correspondence, polynomial time and the statistical implication are outside Lean. The unconditional smallCertificate, boundedDescent and boundedRecovery at ten are propositions in EnumerationGoals without kernel proofs.

| Solution declaration | Paper |
|---|---|
| `pairAlternative` | Theorem 1, positive-length alternative |
| `row_sum` | Theorem 1, cancellation of pendant lengths |
| `checked_row` | Theorem 2, exact integer row condition |
| `finite_equivalence` | Theorem 2, equivalence of the table and real certificate conditions |
| `checkedSmallCertificate` | Theorem 2, consequence of the table hypothesis |
| `stable` | Section 3, perturbation bound |
| `preserveSplit` | Lemma 3, preservation of common splits |
| `disagreement` | Theorem 4, extraction of a disagreement |
| `any_width` | Theorem 5, degree bounded by the number of taxa |
| `lift_move` | Theorem 4, lifting an interchange |
| `exact_lift` | Theorem 4, equality of exact gains |
| `certificate_move` | Section 2, averaging over a certificate |
| `descent_from_table` | Theorem 4, descent given the table hypothesis |
| `refine_width` | Theorem 5, degree monotonicity |
| `recovery_from_table` | Theorem 5, terminal states given the table hypothesis |
| `no_infinite` | Theorem 5, exclusion of infinite descent |
| `reaches_terminal` | Theorem 5, existence of a terminal run |
| `reaches_truth` | Theorem 5, reachability and terminality given the table hypothesis |
| `universal_equivalence` | Theorem 6, exact recovery criterion |

## From graphs to split systems

The taxa are numbered from zero. Orienting internal splits away from the anchor gives a laminar family of nontrivial sides. Add the full nonanchor side and its singleton leaves and order by inclusion. Each proper cluster has a unique minimal strict superset. Every nonsingleton has at least two children. Equality in the internal cluster bound forces binary branching. Adjoining the anchor at the root recovers the unrooted tree. Removing an internal split leaves a degree-four vertex. Either alternative resolution changes just this split.

The children of a common cluster, together with the direction of its complement, form the incident ports. `Ports.Refines` partitions the splits into unions of ports and splits with a side contained in one port. The port containing zero may require complementing a split. `Ports.view` projects the unions and `Ports.fill` substitutes a local tree.

Integer elimination records repeated rows and reconstructs feasible lengths by intersecting intervals. Rerooting the laminar family gives normalized masses. The signed sum across the removed split bounds the change of a gain by the distance error. Lifting uses both orientations at the anchor block. A disagreement gives disjoint binary port trees. Integer gains at scale 2^n convert to real gains, and the number of lower-scoring topologies decreases at every step.

## Finite evidence

The [C++ checker](../checks/certify.cpp) orients away from the last leaf. Relabelling the anchor preserves cut separation, topology adjacency and Pauplin weights. Leaf distance is two plus the number of separating internal splits. At size k, the checker multiplies cut scores by 2^(k−1) and Lean multiplies them by 2^k. Doubling every integer entry and the required total identifies the checker inequalities with `verifiedRow`. The formal equivalence `finite_equivalence` quantifies over all binary pairs with disjoint split sets. The [output](../checks/certificates.txt) records the exhaustive computation for the degree bound.

The [split checker](../checks/split_audit.py) tests all ordered pairs of distinct labelled trees through six leaves, including common splits. Its sixteen-leaf calculation lists all admissible replacements and evaluates the unit-length metric on each neighbor.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness. The independent Challenge supplies the statement placeholders. The [library](../lean/BNNICertificates/) and Solution form the subject of the axiom audit.

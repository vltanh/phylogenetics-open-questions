# Manuscript and Lean statement map

| Manuscript | Verified statement |
|---|---|
| Section 2, rooted component count | `componentSum` sums component counts to the number of changing edges plus one. |
| Section 2, total binary Hamming budget | `binaryLengthBound` sums coordinate capacities to bound the projected tree length. |
| Lemma 1, saturated projection | `saturatedProjection` gives precisely the prescribed codes, connected fibers, and unit Hamming length on nonconstant edges. |
| Lemma 3, component-count implication | `distinctWitnessesBound` bounds the number of pairwise disconnected witnesses of a state. `markerWitnessObstruction` applies that bound to a visited code set with more unmarked codes than the component budget. |

The Lean tree is a finite parent array in increasing topological order. Entries into a state, including the root when applicable, represent its components. Counting entry representatives in the saturated binary tree forces one per observed code. The same representative argument bounds disjoint state-two witnesses.

The manuscript proves the explicit prefix scaffold, the path geometry that produces pairwise disconnected state-two witnesses, and the equivalence of the unrestricted reduction. Complexity and the polynomial-size certificate argument are manuscript results. The reference checks construct the scaffold and forward lifts. The independent checks compare pair-state span intersections and reconstructed ancestral assignments with literal enumeration on small trees.

The [Comparator configuration](../lean/palomar/PhylogeneticNumber/comparator.json) checks the [Challenge](../lean/palomar/PhylogeneticNumber/Challenge.lean) against the [Solution](../lean/palomar/PhylogeneticNumber/Solution.lean). Run `lake env lean scripts/Audit.lean` from `lean` to inspect the target axiom dependencies.

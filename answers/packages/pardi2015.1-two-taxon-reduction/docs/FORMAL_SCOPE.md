# Weighted paths and displayed trees

Lean proves the explicit graph construction, exhaustive path tables, display set formulas, mixed NELP status, the small integer instance, pair restriction, rectangular rigidity and common integer reweighting. Section 1 interprets the display coordinates as rooted weighted trees. The independent enumerators are separate.

The [Challenge](../lean/palomar/NelpPairs/Challenge.lean) imports the network and construction definitions. Its declarations have the same types as the [Solution](../lean/palomar/NelpPairs/Solution.lean). The proof library uses no Challenge declarations.

| Paper | Label | Target in `NelpPairsChallenge` |
|---|---|---|
| Lemma 1 | `lem:rows` | `display_rows` |
| Theorem 2 | `thm:failure` | `mixed_pair` |
| Corollary 3 | `cor:small` | `small_counterexample` |
| Lemma 4 | `lem:witness` | `branch_retained` |
| Section 3, pruning and observations | `sec:restriction` | `restriction_observation` |
| Theorem 5 | `thm:detect` | `nelp_detected_by_pairs` |
| Corollary 6 | `cor:two` | `mixed_reduces_to_two` |
| Theorem 7 | `thm:rectangle` | `rectangular_rigidity` |
| Corollary 8 | `cor:trees` | `tree_side_distinguishes` |
| Theorem 9 | `thm:integer` | `integer_witness` |
| Theorem 7, simultaneous attainment | `thm:rectangle` | `simultaneous_maxima` |
| Theorem 9, arbitrary NELP statuses | `thm:integer` | `integer_reweight` |
| Theorem 5, preservation at the collision length | `thm:detect` | `survives` |

## Counterexample

[Construction.lean](../lean/NelpPairs/Construction.lean) uses the vertex indices 0 for the root, 1 for a, 2 for v, 3 for t, 4 for u, 5 for X and 6 for Y. The Boolean argument is false for T and true for N. The latter has no active vertex at index 2. The record `Params` contains the positive lengths of Figure 1. The function `spectrum` states the display formula.

[Atlas.lean](../lean/NelpPairs/Atlas.lean) checks paths by their final edge, including prefixes to every internal vertex. [Instances.lean](../lean/NelpPairs/Instances.lean) verifies the graph axioms and absence of funnels, uses `Trace.rootClash` for uniqueness and gives paths with the same length through different parents. [Spectrum.lean](../lean/NelpPairs/Spectrum.lean) compares the weighted incoming edges on each pair of paths and computes the shared prefix and pendant lengths. [Counterexample.lean](../lean/NelpPairs/Counterexample.lean) uses `two_indist` to transfer equality of triples to equality on full display codes. The integer specialization bounds the cardinalities of the actual edge sets.

## Restrictions and integer lengths

The network has an active vertex set with the root retained throughout restriction. Each suppression adds every shortcut sum to the existing direct lengths. The predicate `PairReduction` admits all complete suppression sequences with the labels in the specified order. The [collision proof](../lean/NelpPairs/Collision.lean) records the failure of path uniqueness at the original length. The [integer proof](../lean/NelpPairs/IntegerTransport.lean) transports comparisons across the union of the networks, using the equivalent squared determinant bound.

The [audit](../lean/scripts/Audit.lean) checks every library module and the Solution with `collectAxioms`. The permitted axioms are propositional extensionality, classical choice and quotient soundness. The [reference check](../checks/check_routes.py) compares the dependencies of each numbered proof in the paper with the declarations used by Lean.

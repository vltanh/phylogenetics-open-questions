# Formal scope

Lean models rooted weighted displays by compatible paths, root distances and shared prefix lengths. It proves pair detection for all suppression orders, survival at the collision length, the mixed pair reduction, the joint maximum criterion, rectangular rigidity, the tree case and integer reweighting. Section 1 interprets these coordinates as metric trees. The finite enumerators are separate.

The standalone Challenge and the library share definitions. A network has a finite set of active vertices with the root retained in every restriction. Each suppression adds the possible shortcut sums to the existing direct lengths. The predicate `PairReduction` admits all complete suppression sequences, with the labels in the specified order.

| Manuscript | Target in `NelpPairsChallenge` |
|---|---|
| Lemma 1 | `branch_retained` |
| Section 2 (pruning and observations) | `restriction_observation` |
| Theorem 2 | `nelp_detected_by_pairs` |
| Corollary 3 | `mixed_reduces_to_two` |
| Theorem 4 | `rectangular_rigidity` |
| Corollary 5 | `tree_side_distinguishes` |
| Theorem 6 | `integer_witness` |
| Theorem 4, simultaneous attainment | `simultaneous_maxima` |
| Theorem 6, arbitrary NELP statuses | `integer_reweight` |
| Theorem 2, preservation of the collision length | `survives` |

The library proves `Trace.identify` by recovering a path from vertex arrival depths. The proof of `Trace.survives` follows the images of the given paths using `Trace.through`. Its conclusion records a distinct pair at the original length. The integer argument uses `Arith.integer_order` to preserve comparisons across the union of the networks. It represents the bound by the equivalent squared inequality.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

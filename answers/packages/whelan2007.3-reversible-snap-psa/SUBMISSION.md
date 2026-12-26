# Standalone proof package

The standalone ZIP contains the pinned Lean project in the lean directory. Challenge and Solution use the same public definitions.

| Declaration in `ReversibleSnap` | Manuscript correspondence |
| --- | --- |
| `six_leaf_caterpillar_no_center` | Proposition 1 internal path obstruction |
| `depth_legality` | Theorem 3 test at connector vertices and port stems |
| `slot_base` | Theorem 3 terminal slot recurrence |
| `slot_convolution` | Theorem 3 ordered child-slot convolution |
| `slot_capacity` and `centered_slot_capacity` | Theorem 3 maximum slot and centre capacities |
| `snap_proposal_symmetry` | Theorem 2 symmetry pointwise in the forest |
| `snap_normalization` | Theorem 2 proposal normalization for fixed centre count |
| `balanced_ball_fraction` | Theorem 3 follow-on, closed form for the maximal node ball |
| `psa_trace_acceptance` | Theorem 4 symmetric backbone factor cancellation |
| `psa_trace_balance` | Theorem 4 accepted flow summed over pluck traces |
| `boundary_minimum` | Section 4 exact connector parsimony decomposition |

The formalization uses abstract finite centre counts, ordered slot shapes and sums of trace probabilities. The paper derives the counts from unrooted labelled trees, proves the labelled multiplicities, gives the sampling method and runtime, and explains how to reconstruct PSA insertion probabilities from induced trees. The metric-radius and continuous length transport argument is in the manuscript.

[Lean toolchain](lean/lean-toolchain), [Lake manifest](lean/lake-manifest.json), [Comparator configuration](lean/palomar/ReversibleSnap/comparator.json), [Palomar metadata](lean/palomar/ReversibleSnap/formalization.yaml).

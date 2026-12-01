# Manuscript and formal statement correspondence

Namespace: `TimeTreeLimit`. All names below refer to source-reviewed, **uncompiled** proofs. All 125 canonical theorem targets are exported independently by the Palomar comparator. Challenge retains every definition in dependency order and removes only theorem proof bodies; Solution repeats the complete proof sources under the same names, with only a Mathlib import.

## Exact manuscript correspondence

| Manuscript statement | Formal declarations | Scope and dependencies |
|---|---|---|
| Lemma 1: full clock/cost staircase conjugacy | `step_clock_stair`, `step_cost_stair`, `execute_stair`, `grid_program_decomposition`, `scaled_grid_program` | All finite instruction lists, arbitrary real clocks; no shortestness assumption. |
| Lemma 1: continuity, homogeneity, common translation | `continuous_execute`, `continuous_value`, `execute_scale`, `value_scale`, `execute_translate`, `value_translate` | Full concrete clock program, including maxima and coordinate updates. |
| Theorem 1: every integer Manhattan segment expands into legal unit moves | `integer_manhattan_expansion`, `expandGridWalk_cost`, `compressUnitGridWalk_cost`, `grid_minimum_iff_unit_minimum` | Positive strict integer clocks; legality and exact length derived, not assumed. |
| Theorem 1: quantization and finite-walk transfer | `quantize_valid`, `quantize_facet`, `slack_cone`, `slack_facet`, `liftWalk_cost_bound`, `projectGridWalk_cost_bound`, `closeGridWalk_cost_bound`, `distance_eq_grid_limit` | Concrete walks in ordered chambers and their actual equal-time facets; each fixed walk has an explicit finite-grid error. |
| Theorem 1: convergence of the actual program | `step_clock_close`, `step_cost_close`, `execute_close`, `grid_value_error`, `grid_value_small_error` | The small-error premise of the transfer theorem is proved internally. |
| Theorem 1: exact intrinsic L1 value | `distance_eq_value`, `distance_eq_value_from_unit`, `ranked_tree_l1_value`, `ranked_l1_from_unit` | Ordinary explicit premise: published integer FindPath+ minimum for the fixed topology schedule. `ranked_l1_from_unit` instantiates actual maximal coalescent chains and literal unit steps. |
| Theorem 1: exact finite-grid decomposition | `grid_distance_decomposition`, `exact_scaled_decomposition` | The second target states the full arbitrary-spacing identity on actual ranked chambers, with the literal unit-move source premise. |
| Proposition 1: zero-time refinement independence | `chamber_adj_symm`, `reverseWalk_l1_cost`, `distance_l1_prepend_bound`, `distance_l1_append_bound`, `zero_refinement_invariance` | Arbitrary finite zero-cost identification walks at either endpoint. Their identification with representations of one boundary tree is part of the published chamber model. |
| Theorem 2: exact centered interpretation and Nδ error | `centered_clock_cone`, `centered_clock_error`, `centered_clock_l1_error`, `rounded_centered`, `corrected_grid_value`, `distance_l1_endpoints_lipschitz`, `corrected_grid_error`, `ranked_corrected_grid_error` | Common translation is removed by a proved program identity. The metric endpoint bound supplies Nδ, not 2Nδ. |
| Theorem 2: uncorrected interval | `uncorrected_grid_interval` | Both bounds `(K−N)δ` and `(K+N)δ`. |
| Theorem 2: sharp coefficient | `near_source_floor`, `near_target_floor`, `near_centered_translate`, `sharp_rounding_family`, `sharp_rounding_coefficient` | Explicit strict one-chamber inputs; error exactly `N(1−2ε)` at δ=1; every nonnegative coefficient below N is refuted. No source shortestness premise is needed. |
| Theorem 3: sharp global Euclidean comparison | `l2_le_l1`, `l1_le_sqrt_mul_l2`, `walk_cost_comparison`, `distance_norm_comparison` | Norm inequalities pass through the same finite legal walks and infima. Nonempty walk sets are obtained from the source theorem for actual endpoints. |
| Theorem 3: both sharp endpoints and scalar obstruction | `walk_projection_lower`, `distance_in_one_chamber`, `sharp_dimension_example`, `sharp_single_coordinate`, `no_scalar_conversion` | The global ordered-clock projection proves exact same-chamber distances. The scalar obstruction is formalized in every dimension at least two. The corresponding obstruction for grid limits follows from Theorem 1. |
| Euclidean distance certificate | `euclidean_value_certificate`, `ranked_euclidean_certificate`; `l2_triangle`, `walk_cost_comparison` | Exact L1 value supplies both certified endpoints. Straightening consecutive within-chamber moves uses convexity and the triangle inequality. Python's rational squared-chord extraction is separately checked, not extracted from Lean. |
| Common height ceiling in Section 1 | `clip_clock_fixed`, `clip_clock_cone`, `clip_l1_le`, `clip_l2_le`, `clip_walk_bounded`, `clip_walk_cost`, `bounded_competitor` | Every competitor has an endpoint-preserving competitor below the ceiling with no greater length, establishing equality of the bounded and unbounded infima. |

## Imported background, stated precisely

The source premise in `ranked_l1_from_unit` is:

```lean
∀ p q : IClock N, IValid p → IValid q →
  UnitGridMinimum ChamberAdj (c,p) (d,q)
    ((execute 1 es (embed 1 p) (embed 1 q)).2)
```

Here `es` is the fixed ranked FindPath schedule, whose raise/cross/settle interpretation is written explicitly in the manuscript. `UnitGridMinimum` includes both existence of a literal unit path realizing the cost and comparison with every such path. It is the published FindPath+ shortestness statement expressed in occupied-rank coordinates after the documented stable-gap compression. It contains no continuous distance or convergence assumption.

`UnitGrid` proves equivalence with the macro representation before applying the new theorem. `Walks` proves both directions of the discrete/continuous comparison; `Program` and `Metric` prove the new analytic approximation required to conclude equality. These are the central new metric proofs, not external premises.

The standard identifications of rooted ranked binary trees with maximal lineage-partition chains, consecutive-rank RNNI with one-partition adjacency, and the published glued path metric with finite chamber walks remain background. A source theorem is an ordinary hypothesis, not a custom Lean axiom. The identification of `crossings es` with RNNI distance and its quadratic bound are inherited from ranked FindPath shortestness.

## Claims outside kernel scope

The paper's operation count follows the explicit loop structure: N scans/raises, at most N(N−1)/2 crossings, and N settles. Python's implementation, the correspondence of its raw arrays with the formal chamber encoding, arithmetic-operation complexity, rational bit-complexity discussion, and PDF generation are not claimed to be extracted or kernel-verified. Independent checks address concrete execution, while the generic mathematical statements apply to all dimensions.

The source-reviewed proofs have not been elaborated. The supplied `scripts/Audit.lean` is an unexecuted runtime axiom audit. Palomar comparator and NanoDa have not been run.

## Canonical module roles

| Module | Role |
|---|---|
| `Defs` | Actual coalescent chains, adjacency, ordered clocks, concrete walk models, and clock program. |
| `Program` | Exact staircase conjugacy, scaling, translation, continuity, and perturbation bounds. |
| `Norms` | Segment norms, intrinsic comparison, global clock projection, sharp examples, scalar obstruction. |
| `Walks` | Concrete quantization/projection of finite walks, endpoint continuity, and metric-limit theorem. |
| `IntegerPaths` | Legal unit-coordinate realization with exact Manhattan length. |
| `UnitGrid` | Exact unit/macro path transformations and source-minimum equivalence. |
| `Metric` | Program limit, intrinsic identification, exact correction, Nδ error, Euclidean bounds. |
| `Quotient` | Zero-cost endpoint-refinement invariance. |
| `Sharp` | Explicit sharp rounding family and optimality of N. |
| `Height` | Nonexpanding height clipping and bounded competitor construction. |
| `Main` | Headline theorems on actual ranked chambers with only literal source shortestness imported. |

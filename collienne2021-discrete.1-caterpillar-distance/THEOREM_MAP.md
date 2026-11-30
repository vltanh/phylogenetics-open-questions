# Paper / formal statement correspondence

**Result status: Claimed. All Lean proofs are source-reviewed and uncompiled.**

The standalone Solution includes the complete dependency-ordered sources under `CaterpillarDistance` and the attributed companion namespaces `TimeTreeLimit` and `CompressedDCT`. Challenge retains the same definitions and signatures and replaces theorem bodies only. The source synchronizer compares the full replay, checks namespace/section nesting, and rejects proof holes or custom axiom declarations in canonical sources and Solution. These are text checks, not Lean elaboration.

## New numbered statements

| Paper | Canonical declarations | What is proved |
| --- | --- | --- |
| Proposition 1: ranked refinement | `fine_cover`, `fine_first_minimum`, `fine_second_minimum`, `fine_cost_eq_chartCost` in `Atlas.lean` | Every physical profile has an actual leaf order, its first two leaves are the duplicated minimum, and the remaining clocks have precisely the chart norm. |
| Proposition 1: finite chart subdivision | `affine_order_iff`, `refineCovered_cost`, `chart_segment_refines`, `chart_walk_refines`, `fine_distance_eq_chart` in `Subdivision.lean` | Actual fine-chamber walks are constructed from a generic finite affine interval subdivision; their total lengths are equal. No tree-specific isometry is assumed. |
| Proposition 1: actual tree states | `catParent_realizer`, `profile_from_fine`, `cat_facet_profile`, `cat_bottom_swap`, `cat_adjacent_swap` in `Chain.lean`; `zero_tie_gallery` in `Gallery.lean` | Nested prefix clades remove the arbitrary bottom orientation. Actual adjacent NNI facets identify exactly the required equal-height refinements, and every refinement fiber has a finite zero-cost gallery. |
| Proposition 1: both path directions | `walk_realization`, `fine_walk_lift`, `cat_metric_eq_fine` in `SourceBridge.lean` | Literal ranked-clade chamber walks and physical profile walks have the same complete cost sets, including endpoint refinements. |
| Theorem 2: lower bound | `capped_score_bound`, `capped_score_lipschitz`, `cherry_scalar`, `potential_chart_expression`, `potential_chart_lipschitz`, `chart_walk_lower` in `Potential.lean` | The potential is 1-Lipschitz in each true internal-clock norm and telescopes along every competitor. Empty non-cherry remainder and ties are included. |
| Theorem 2: upper bound | `shared_middle_left`, `shared_middle_right`, `four_piece_scalar`, `four_piece_leaf_length`, `four_piece_cost`, `chart_distance_formula` in `Upper.lean` | The explicit four-segment route is legal for arbitrary, including disjoint, cherries and has exactly the stated cost. |
| Theorem 2: full intrinsic metric | `caterpillar_l1_formula` in `Subdivision.lean`; `cat_metric_formula` in `SourceBridge.lean` | The lower and upper bounds identify the actual caterpillar chamber distance. |
| Theorem 3: complete discrete formula | `discrete_schedule_formula`, `ranked_distance_crossings`, `dct_caterpillar_formula` in `SourceBridge.lean` | The literal unit-move graph distance for arbitrary positive strict integer clocks is the ranked distance plus the profile formula. |

## Replayed transfer, rather than an assumed new result

Seven companion modules are included unchanged from `collienne2021-discrete.5-l1-discretization`:

| Modules | Relevant declarations | Role |
| --- | --- | --- |
| `Defs`, `Program` | `execute_stair`, `grid_program_decomposition`, `continuous_value` | Exact rank-staircase conjugacy for every finite schedule and continuity of its zero-spacing cost. |
| `IntegerPaths`, `UnitGrid` | `integer_manhattan_expansion`, `grid_minimum_iff_unit_minimum` | Every strict integer Manhattan segment expands to actual legal unit clock moves with the same cost. |
| `Norms`, `Walks` | `liftWalk`, `projectGridWalk`, `distance_eq_grid_limit` | Concrete finite-walk quantization/projection, endpoint corrections, and the metric transfer. |
| `Metric`, `UnitGrid` | `grid_value_small_error`, `distance_eq_value_from_unit`, `grid_distance_decomposition` | The needed limit hypothesis is derived from the program, then the exact discrete decomposition is proved. |

Nine additional `CompressedDCT` modules are copied unchanged from the `.2` companion. They supply stable suffix-gap compression, legal clock paths, actual topology transition validity, and exact source/compiled trace assembly. Their full definitions and proofs are also replayed. The correspondence between that raw trace model and the three clock-program operations is the documented source/prose interface; no new cross-model kernel equality is asserted.

These are companion research proofs, not cited as independently published or machine-verified background. Their definitions and proofs are inside both the canonical package and full standalone replay.

## Explicit external foundations

The main theorem has two external mathematical inputs.

1. `AffineIntervalSubdivision`: a generic finite cover of `[0,1]` by closed cells defined by affine inequalities admits a finite subordinate subdivision. Its statement contains no tree, metric, formula, or caterpillar assumption. The paper gives the elementary sorted-boundary argument. The new code instantiates its inequalities, assembles fine walks, and proves exact length preservation.
2. `source`: for the fixed ranked FindPath schedule and every pair of valid integer clock vectors, the original program value is a minimum in the **literal unit graph** on concrete prefix-clade caterpillars. Published FindPath+ shortestness supplies the value; published DCT caterpillar convexity supplies a restricted caterpillar minimum. Neither continuous optimality nor the new formula is assumed.

The published ranked inversion formula, its Chan–Pătraşcu backend, and the ordinary nested-prefix representation of caterpillars are identified in the source audit. The chosen schedule’s topology description is the same documented source interface used in the companion transfer.

The formal unit graph has no fixed ceiling. The primary source's discussion accompanying Algorithm 3, page 12, proves distance independence of every ceiling at least the larger endpoint root height. That established equality identifies the formal value with each admissible DCT_m; it is not presented as a newly kernel-derived height theorem here.

## Other claims and boundaries

`Probes.lean` proves validity of the baseline and all one-clock perturbations, their unit Manhattan separation, and `all_clocks_necessary`, the finite-transcript adversary lemma behind the linear explicit-input lower bound. Exactness on the zero/unit examples is an explicit premise of this general observation lemma.

The linear scans, raw nested-tree parser, inversion/record reduction, theoretical word-RAM accounting, Python implementation, and bit accounting are described and source-reviewed in the paper. They are not claimed as extracted or kernel-verified Python code. The independent checker compares the implementation against literal graph BFS and the published ranked definitions.

The practical Fenwick backend is O(n log n). The theoretical O(n√(log n)) bound uses the published inversion algorithm and is not claimed as implemented in Python.

# Paper and formal-source correspondence

**Result status: Claimed. Formal status: pinned build, all 59 target audits and both Comparator kernels pass; complete axiom audit covers 445 declarations.**

The 59 target headers below are copied literally from the proof library into an independent Challenge and matching Solution. The shared definitions are copied literally. All 135 original library theorem/lemma headers and both definition files are preserved. These source comparisons supplement the executed kernel checks.

## Scope boundaries

- The formal model is an actual incoming-edge annotated binary Markov pruning expression, with a finite explicit family of rank-product maps. The incoming root edge is set to fidelity one in the graph interpretation.
- Valid descendant-before-ancestor rankings, distinct taxon labels, and complete insertion/ranking enumeration are mathematical graph arguments in paper Sections 2 and 3, with independent finite executable checks. They are not encoded as a verified Python parser or enumerator.
- The generic main target assumes nonempty pendant rank spans, which suffices for positive likelihood. Valid clock rankings give nonempty crossing intervals on every actual edge, hence finite positive actual edge lengths for interior centers.
- Theorem 5 has a genuine finite optimization target: a finite dyadic family is maximized after proving cube coverage and an explicit modulus. It does not assume that the adaptive search eventually finds a final certificate.
- Section 5 proves the actual loop coverage invariant and termination by longest-axis depth caps, finite dyadic states and no repeated states. Source targets prove these analytic/combinatorial components, while no operational semantics for the queue program is claimed.
- Uniform one-leaf marginals justify the executable site upper clip at 1/q and initial q^-N bound. The paper proves this model property; the generic pruning library only needs upper bound one for its Lipschitz and interval statements.
- Absolute epsilon is measured in raw ordered-pattern likelihood. Relative mode certifies U/B <= 1+rho. Its depth proof uses rho times the initial incumbent; this is not a claim that the final absolute gap is at most that initial tolerance.
- All generated midpoints are interior; a valid supplied seed may include unit increments between tied incomparable heights, while every actual edge remains finite and positive.

## Reused source

The eight CherryBounds modules and rational cherry-bound CLI are included standalone from hendy2003.4 (PR 231), with its verified compiler proof repairs synchronized during integration. Their original statements and definition bodies are unchanged. ClockSearch.Defs/Pruning adapt the equal-input background from dinh2016.1 (PR 219). Those earlier results are credited rather than presented as new targets of this question.

## Exact target index

| Module | Target | Paper component |
|---|---|---|
| `Cube` | `unit_product` | Section 2 and Lemma 2: clock coordinates, Lipschitz bounds and positivity |
| `Cube` | `product_lipschitz` | Section 2 and Lemma 2: clock coordinates, Lipschitz bounds and positivity |
| `Cube` | `rank_lift_cube` | Section 2 and Lemma 2: clock coordinates, Lipschitz bounds and positivity |
| `Cube` | `interior_edge_fidelity` | Section 2 and Lemma 2: clock coordinates, Lipschitz bounds and positivity |
| `Cube` | `ranked_likelihood_bounds` | Section 2 and Lemma 2: clock coordinates, Lipschitz bounds and positivity |
| `Cube` | `ranked_likelihood_lipschitz` | Section 2 and Lemma 2: clock coordinates, Lipschitz bounds and positivity |
| `Cube` | `height_difference` | Section 2 and Lemma 2: clock coordinates, Lipschitz bounds and positivity |
| `Cube` | `positive_increments_strict_heights` | Section 2 and Lemma 2: clock coordinates, Lipschitz bounds and positivity |
| `Cube` | `exponential_rank_product` | Section 2 and Lemma 2: clock coordinates, Lipschitz bounds and positivity |
| `Cube` | `nonnegative_increments_cube` | Section 2 and Lemma 2: clock coordinates, Lipschitz bounds and positivity |
| `Cube` | `interior_clock_realization` | Section 2 and Lemma 2: clock coordinates, Lipschitz bounds and positivity |
| `Cube` | `interiorize_bounds` | Section 2 and Lemma 2: clock coordinates, Lipschitz bounds and positivity |
| `Cube` | `interiorize_likelihood` | Section 2 and Lemma 2: clock coordinates, Lipschitz bounds and positivity |
| `Cube` | `prune_positive` | Section 2 and Lemma 2: clock coordinates, Lipschitz bounds and positivity |
| `Cube` | `ranked_likelihood_positive` | Section 2 and Lemma 2: clock coordinates, Lipschitz bounds and positivity |
| `Compact` | `ranked_likelihood_continuous` | Lemma 2 and Lemma 4: compact closure, finite grids and depth |
| `Compact` | `ranked_cube_maximum` | Lemma 2 and Lemma 4: compact closure, finite grids and depth |
| `Compact` | `finite_chart_maximum` | Lemma 2 and Lemma 4: compact closure, finite grids and depth |
| `Compact` | `interior_grid_bounds` | Lemma 2 and Lemma 4: compact closure, finite grids and depth |
| `Compact` | `interior_grid_cover` | Lemma 2 and Lemma 4: compact closure, finite grids and depth |
| `Compact` | `finite_grid_epsilon` | Lemma 2 and Lemma 4: compact closure, finite grids and depth |
| `Compact` | `finite_clock_epsilon` | Lemma 2 and Lemma 4: compact closure, finite grids and depth |
| `Compact` | `finite_edge_upper_bounds` | Lemma 2 and Lemma 4: compact closure, finite grids and depth |
| `Compact` | `finite_dyadic_depth` | Lemma 2 and Lemma 4: compact closure, finite grids and depth |
| `Projection` | `projected_mass_nonnegative` | Lemma 1 and Section 3: projection and completion classes |
| `Projection` | `projected_mass_probability` | Lemma 1 and Section 3: projection and completion classes |
| `Projection` | `projection_dominates` | Lemma 1 and Section 3: projection and completion classes |
| `Projection` | `projected_likelihood_bound` | Lemma 1 and Section 3: projection and completion classes |
| `Projection` | `completion_class_bound` | Lemma 1 and Section 3: projection and completion classes |
| `Projection` | `monotone_class_bound` | Lemma 1 and Section 3: projection and completion classes |
| `Projection` | `prune_completion_class` | Lemma 1 and Section 3: projection and completion classes |
| `Projection` | `ordered_relative_likelihood` | Lemma 1 and Section 3: projection and completion classes |
| `Projection` | `refresh_average` | Lemma 1 and Section 3: projection and completion classes |
| `Projection` | `refresh_semigroup` | Lemma 1 and Section 3: projection and completion classes |
| `Interval` | `upper_kernel_bounds` | Lemma 3: interval upper certificates |
| `Interval` | `upper_kernel_dominates` | Lemma 3: interval upper certificates |
| `Interval` | `upper_prune_bounds` | Lemma 3: interval upper certificates |
| `Interval` | `interval_prune_upper` | Lemma 3: interval upper certificates |
| `Interval` | `interval_site_upper` | Lemma 3: interval upper certificates |
| `Interval` | `rank_interval_contains` | Lemma 3: interval upper certificates |
| `Interval` | `interval_likelihood_upper` | Lemma 3: interval upper certificates |
| `Search` | `box_midpoint_interior` | Lemma 3, Lemma 4, Section 5 and Corollary 6: finite search and relative stopping |
| `Search` | `box_midpoint_distance` | Lemma 3, Lemma 4, Section 5 and Corollary 6: finite search and relative stopping |
| `Search` | `midpoint_upper_certificate` | Lemma 3, Lemma 4, Section 5 and Corollary 6: finite search and relative stopping |
| `Search` | `box_bisect_cover` | Lemma 3, Lemma 4, Section 5 and Corollary 6: finite search and relative stopping |
| `Search` | `scalar_grid_cover` | Lemma 3, Lemma 4, Section 5 and Corollary 6: finite search and relative stopping |
| `Search` | `dyadic_grid_cover` | Lemma 3, Lemma 4, Section 5 and Corollary 6: finite search and relative stopping |
| `Search` | `grid_box_properties` | Lemma 3, Lemma 4, Section 5 and Corollary 6: finite search and relative stopping |
| `Search` | `finite_dyadic_epsilon` | Lemma 3, Lemma 4, Section 5 and Corollary 6: finite search and relative stopping |
| `Search` | `no_expansion_at_depth` | Lemma 3, Lemma 4, Section 5 and Corollary 6: finite search and relative stopping |
| `Search` | `split_depth_cap` | Lemma 3, Lemma 4, Section 5 and Corollary 6: finite search and relative stopping |
| `Search` | `total_depth_cap` | Lemma 3, Lemma 4, Section 5 and Corollary 6: finite search and relative stopping |
| `Search` | `finite_state_count` | Lemma 3, Lemma 4, Section 5 and Corollary 6: finite search and relative stopping |
| `Search` | `finite_visited_bound` | Lemma 3, Lemma 4, Section 5 and Corollary 6: finite search and relative stopping |
| `Search` | `global_epsilon_certificate` | Lemma 3, Lemma 4, Section 5 and Corollary 6: finite search and relative stopping |
| `Search` | `relative_global_certificate` | Lemma 3, Lemma 4, Section 5 and Corollary 6: finite search and relative stopping |
| `Search` | `relative_depth` | Lemma 3, Lemma 4, Section 5 and Corollary 6: finite search and relative stopping |
| `Search` | `relative_interval_ratio` | Lemma 3, Lemma 4, Section 5 and Corollary 6: finite search and relative stopping |
| `Main` | `finite_clock_dyadic_epsilon` | Theorem 5: finite-positive epsilon-global clock likelihood |

The full literal Lean statements, including every hypothesis and binder, are in `docs/targets.json`. The Challenge has 59 intentional holes; the implementation and Solution have none.

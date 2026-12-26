# Paper and Lean

Lean proves the supported likelihood, path, selection, incidence and finite-generator results. It proves the priority theorem, the strict stationary averaging inequality and the reduced binary counterexample, including the ancestral sums, disconnected strict region and cover by path-connected halves. For the symmetric sign-paired family Lean proves disconnection for any maximizing label cell missing the uniform point. Compactification, passage to suprema, the clock interpretation, rooted triple identification and lifting to unreduced frequencies are manuscript arguments.

The library uses `MLRegions` and the self-contained comparison uses `MLRegionsChallenge`. The [machine-readable map](checks/targets.json) lists the source module, declaration and paper location. `FiniteAt` requires the fitted support to contain the data support. `SeparatedRegion` compares against the distributions of the topologies required to lose strictly.

| Paper | Declarations | Interpretation |
|---|---|---|
| Section 2 | `self_score_strict`, `optimal_mix_strict`, `approximate_gap` | Positive motion to a fit makes that distribution unique. |
| Section 3 | `region_path_connected`, `separated_region_path_connected`, `selected_region_path_connected` | Attained fit, strict comparison and distribution selection use different hypotheses. |
| Proposition 3.4 | `slide_continuous`, `slide_preserves_incidence`, `slide_endpoints`, `slide_fixes_diagonal` | Deformation of the optimizer incidence space. |
| Section 4 | `finite_generator_region`, `restricted_generator_region` | The observation function is any deterministic map of independent finite choices. |
| Theorem 5.1 | `exclusive_region`, `priority_connected`, `priority_paths`, `priority_by_contrasts` | A connected family dense in the exclusive set suffices. The path version uses paths into this family. |
| Lemma 5.2 | `agreement_decreases` | The matrix has positive entries and preserves the weights. Some column of the second matrix distinguishes rows. |
| Theorem 6.1 | `cherry_rows`, `tree_valid`, `weak_connected` | Ancestral sums for the paired sign patterns, model validity and the weak cell. |
| Theorem 6.1 | `score_tangent`, `barrier_excluded`, `self_strict_AB`, `strict_disconnected` | Strict data exclude the zero contrast plane. Model points occur on both sides. |
| Theorem 6.1 | `strict_half`, `split_strict` | Disconnection and a cover by path-connected halves imply exactly two components. |
| Theorem 6.2 | `axis_rows`, `axis_valid`, `axis_bounds`, `axis_zero`, `axis_label`, `connected_forces_center`, `arbitrary_partition` | With paired observations every label missing the uniform point has a disconnected cell. |

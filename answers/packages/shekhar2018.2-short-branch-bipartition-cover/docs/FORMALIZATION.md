# Formal scope

Lean proves the iid cover and second-moment estimates, compatibility collisions, clade and window arithmetic, coupling, protected-triple trials, stem limit, finite absorption estimate and long-branch cap.

The manuscript applies the finite laws to species trees using the cited monophyly and split formulas, sampling consistency and the exponential holding laws. The generator argument in Lean takes continuity and the finite forward equation as hypotheses. The tree constructions, derivation of that equation and asymptotic comparisons appear in the paper.

[Paper](paper.pdf) · [Challenge](../lean/palomar/BipartitionCover/Challenge.lean) · [Solution](../lean/palomar/BipartitionCover/Solution.lean) · [Comparator](../lean/palomar/BipartitionCover/comparator.json)

The table lists the library declarations. The corresponding Challenge targets have the same short names in the namespace `BipartitionCoverChallenge`.

| Paper | Lean source | Theorem |
| --- | --- | --- |
| Lemma 1 | [Arithmetic](../lean/BipartitionCover/Arithmetic.lean) | `clade_floor_minimum` |
| Lemma 1 even formula | [Arithmetic](../lean/BipartitionCover/Arithmetic.lean) | `universal_floor_even` |
| Lemma 1 odd formula | [Arithmetic](../lean/BipartitionCover/Arithmetic.lean) | `universal_floor_odd` |
| Section 4 sharper central confidence bound | [Arithmetic](../lean/BipartitionCover/Arithmetic.lean) | `central_split_upper` |
| Lemma 4 binomial induction | [Arithmetic](../lean/BipartitionCover/Arithmetic.lean) | `central_binomial_window` |
| Lemma 4 binomial ratio | [Arithmetic](../lean/BipartitionCover/Arithmetic.lean) | `central_seven_eighths` |
| Lemma 4 star marginals | [Arithmetic](../lean/BipartitionCover/Arithmetic.lean) | `star_split_window` |
| Lemma 3 compatible-set uniqueness | [Collision](../lean/BipartitionCover/Collision.lean) | `large_compatible_unique` |
| Lemma 3 tree-side compatibility | [Collision](../lean/BipartitionCover/Collision.lean) | `same_side_laminar` |
| Lemma 3 collision mass | [Collision](../lean/BipartitionCover/Collision.lean) | `exchangeable_collision_bound` |
| Theorem 5 first moment | [FiniteLaw](../lean/BipartitionCover/FiniteLaw.lean) | `first_moment_formula` |
| Theorem 5 second moment | [FiniteLaw](../lean/BipartitionCover/FiniteLaw.lean) | `second_moment_formula` |
| Theorem 2 union bound | [FiniteLaw](../lean/BipartitionCover/FiniteLaw.lean) | `cover_union_bound` |
| Theorem 2 uniform bound | [FiniteLaw](../lean/BipartitionCover/FiniteLaw.lean) | `cover_uniform_bound` |
| Theorem 5 Cauchy--Schwarz | [SecondMoment](../lean/BipartitionCover/SecondMoment.lean) | `positive_functional_second_moment` |
| Theorem 5 exact iid Cauchy--Schwarz | [SecondMoment](../lean/BipartitionCover/SecondMoment.lean) | `iid_second_moment_bound` |
| Theorem 5 finite obstruction | [SecondMoment](../lean/BipartitionCover/SecondMoment.lean) | `finite_cover_obstruction` |
| Theorem 5 logarithmic regime | [Analytic](../lean/BipartitionCover/Analytic.lean) | `logarithmic_obstruction_conditions` |
| Theorem 2 exponential bound | [Analytic](../lean/BipartitionCover/Analytic.lean) | `cover_exponential_bound` |
| Section 4 confidence obstruction | [Analytic](../lean/BipartitionCover/Analytic.lean) | `confidence_obstruction` |
| Lemma 6 finite coupled-law event bound | [Transfer](../lean/BipartitionCover/Transfer.lean) | `coupled_event_bound` |
| Lemma 6 dependent edge/locus union | [Transfer](../lean/BipartitionCover/Transfer.lean) | `finite_event_union_bound` |
| Lemma 6 coupling-error bound | [Transfer](../lean/BipartitionCover/Transfer.lean) | `coupled_union_bound` |
| Section 4 positive branch transfer | [Transfer](../lean/BipartitionCover/Transfer.lean) | `positive_branch_transfer` |
| Section 4 combined lower bound | [Transfer](../lean/BipartitionCover/Transfer.lean) | `combine_obstructions` |
| Lemma 4 integer window | [Window](../lean/BipartitionCover/Window.lean) | `integer_window_parameters` |
| Lemma 4 collision denominator | [Window](../lean/BipartitionCover/Window.lean) | `interior_binomial_lower` |
| Lemma 4 pair bound | [Window](../lean/BipartitionCover/Window.lean) | `collision_to_window_bound` |
| Section 4 logarithmic window size | [Window](../lean/BipartitionCover/Window.lean) | `logarithmic_window_size` |
| Theorem 5 applied to the star marginal/collision inputs | [Window](../lean/BipartitionCover/Window.lean) | `central_window_obstruction` |
| Theorem 7 wrong-pair split incompatibility | [Blockers](../lean/BipartitionCover/Blockers.lean) | `crossing_cherry_pairs` |
| Theorem 7 exact independent-locus row | [Blockers](../lean/BipartitionCover/Blockers.lean) | `coin_row_survival` |
| Theorem 7 exact independent-block product | [Blockers](../lean/BipartitionCover/Blockers.lean) | `independent_blocker_failure` |
| Theorem 7 exact logarithmic inversion | [Blockers](../lean/BipartitionCover/Blockers.lean) | `blocker_logarithmic_obstruction` |
| Theorem 7 lower probability floor | [Blockers](../lean/BipartitionCover/Blockers.lean) | `blocker_exponential_scale` |
| Theorem 7 finite protected-stem probability | [Blockers](../lean/BipartitionCover/Blockers.lean) | `triple_blocker_bounds` |
| Theorem 7 explicit finite-tree sample obstruction | [Blockers](../lean/BipartitionCover/Blockers.lean) | `finite_triple_obstruction` |
| Corollary 8 prescribed positive-length transfer | [Blockers](../lean/BipartitionCover/Blockers.lean) | `fixed_length_transfer` |
| Corollary 8 perturbed confidence obstruction | [Blockers](../lean/BipartitionCover/Blockers.lean) | `perturbed_confidence_obstruction` |
| Theorem 9. Limit of protected-stem experiments | [LongBranch](../lean/BipartitionCover/LongBranch.lean) | `finite_stem_limit` |
| Theorem 9. Uniform logarithmic obstruction | [LongBranch](../lean/BipartitionCover/LongBranch.lean) | `uniform_stem_obstruction` |
| Theorem 9. Generator identity | [LongBranch](../lean/BipartitionCover/LongBranch.lean) | `absorption_eigenfunction` |
| Theorem 9. Finite-population absorption bound | [LongBranch](../lean/BipartitionCover/LongBranch.lean) | `finite_absorption_tail` |
| Theorem 9. Sufficient long-branch cap | [LongBranch](../lean/BipartitionCover/LongBranch.lean) | `long_branch_cap` |
| Theorem 9. Exact confidence restriction | [LongBranch](../lean/BipartitionCover/LongBranch.lean) | `exact_stem_obstruction` |

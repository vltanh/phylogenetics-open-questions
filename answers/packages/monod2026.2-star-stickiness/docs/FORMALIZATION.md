# Proof map

The [paper](paper.tex) uses projective classes. The Lean namespace `StarStickinessDraft` works with representatives. A distinct competitor has `0 < Radius (v-z)`, so the uniqueness statements refer to classes. Replacing any observation by a translate leaves its ranges and extremal sets unchanged.

## Reading the definitions

The [model definitions](../lean/StarStickiness/Model.lean) use the following conventions.

- `Ultra` imposes the three-point rule. A proper cut is nonempty and different from `univ`. The active triangle rules test its feasibility at a given clock tree. Its cut score uses the extremal sets of the residual.
- `palmFan` represents the four-point condition. `onFan` gives membership and `fits` gives membership in an individual cone. The comparison predicates apply to arbitrary vectors. A mean must also belong to the space.
- `faceSystem` and `candidates` use nonnegative slack on cone rows. `fanPerturb` tests point contamination, `fanGrowth` measures the global margin and `coneWitness` selects a persistent mean on each tied cone.
- `radial` uses the positive part of a directional distance slope. The predicates `scoreTest` and `separates` supply sufficient conditions for the bound on `failure` in terms of `risk`. Measure inequalities apply to arbitrary sets via outer measure. A test sum is over the first `m` observations and empirical losses use the same unnormalized sum.

The four-point space is represented by a finite cover that can contain redundant cones. The theorem `palm_membership` identifies this union with the ordered quartet inequalities. The general cone results specialize to any finite cover by the allowed rows. For the tree model, `E` is the type of distinct unordered leaf pairs. With at least three leaves it is nonempty.

## Numbered statements

The [target list](../lean/scripts/targets.json) indexes the [Challenge](../lean/palomar/StarStickiness/Challenge.lean). The [Solution](../lean/palomar/StarStickiness/Solution.lean) proves the Challenge statements with the corresponding `StarStickinessDraft.Proofs` declarations. The [audit](../lean/scripts/Audit.lean) follows proof terms, including unlisted intermediate lemmas, until it reaches another indexed declaration. The [route table](paper_routes.tsv) records the manuscript citations, and [the comparison](../checks/check_routes.py) checks direct dependencies after grouping by source label.

| Paper statement | Comparator declarations and proof modules | Further proof declarations |
| --- | --- | --- |
| Cut rays (`lem:ray`) | `ray_distance` ([Ray](../lean/StarStickiness/Ray.lean)), `ray_loss` ([Ray](../lean/StarStickiness/Ray.lean)), `population_derivative` ([Derivative](../lean/StarStickiness/Derivative.lean)) |   |
| Supporting inequality and level sets (`lem:support`) | See proof declarations | `distance_support`, `linear_lower`, `loss_support`, `law_linear`, `law_gap`, `same_distances` |
| Ambient test (`lem:ambient`) | `ambient_star_cut_criterion` ([Margins](../lean/StarStickiness/Margins.lean)), `law_cut_criterion` ([Law](../lean/StarStickiness/Law.lean)) | `ambient_margin`, `law_margin`, `law_tie` |
| Loss contrasts (`lem:delta`) | See proof declarations | `delta_bound`, `delta_coercive` |
| Sign of empirical sums (`lem:sign`) | See proof declarations | `iid_sign`, `iid_hits`, `iid_positive` |
| Finite reduction of the geometry (`lem:fan`) | `palm_membership` ([TreeFan](../lean/StarStickiness/TreeFan.lean)), `tests_finite` ([TreeFan](../lean/StarStickiness/TreeFan.lean)) | `eventually_fits`, `elementary_finite`, `tangent_segment`, `normalize_coarser`, `coarser.order`, `coarser.tangent`, `unit_radius`, `normalize_unit`, `finite_floor` |
| Reducing scores to elementary directions (`lem:elementary`) | `finite_tests` ([Directions](../lean/StarStickiness/Directions.lean)) | `affinePieces.elementary_le`, `score_pieces` |
| Forward expansion (`lem:fanray`) | `along_distance` ([FanRay](../lean/StarStickiness/FanRay.lean)), `along_loss` ([FanRay](../lean/StarStickiness/FanRay.lean)) |   |
| Optimization on a cone (`thm:cone`) | `cone_criterion` ([Cone](../lean/StarStickiness/Cone.lean)) | `pointwise_gap`, `finite_gap`, `finite_ray_bound`, `along_necessary` |
| Finite ties (`thm:conetie`) | `cone_tie` ([FanTies](../lean/StarStickiness/FanTies.lean)) | `cone_atom`, `cone_strict`, `cone_flat`, `displacement_zeros` |
| All tangent directions (`thm:tangent`) | `tangent_strict` ([Tangent](../lean/StarStickiness/Tangent.lean)), `tangent_sign` ([Tangent](../lean/StarStickiness/Tangent.lean)) | `sign_aux` |
| Cone programs (`thm:qp`) | `cone_qp` ([FanTies](../lean/StarStickiness/FanTies.lean)), `cone_sample_exists` ([FanExistence](../lean/StarStickiness/FanExistence.lean)), `fan_sample_exists` ([FanExistence](../lean/StarStickiness/FanExistence.lean)) | `cone_argmin` |
| Finite search (`thm:enumerate`) | `candidates_finite` ([Stations](../lean/StarStickiness/Stations.lean)), `candidate_exists` ([Stations](../lean/StarStickiness/Stations.lean)), `finite_fan` ([Stations](../lean/StarStickiness/Stations.lean)) | `Best.stationary`, `Best.extend`, `same_slack_radii`, `largest_binding`, `finite_optimization` |
| Mean set (`thm:polyhedra`) | `fan_polyhedra` ([Stations](../lean/StarStickiness/Stations.lean)) | `cone_radii` |
| Moments and existence (`lem:fanmoment`) | `fan_derivative` ([FanMoment](../lean/StarStickiness/FanMoment.lean)), `cone_law_exists` ([FanExistence](../lean/StarStickiness/FanExistence.lean)), `fan_law_exists` ([FanExistence](../lean/StarStickiness/FanExistence.lean)) | `fan_score_measurable`, `fan_score_integrable`, `delta_integrable`, `fan_continuous` |
| Cone margin (`thm:conelaw`) | `cone_margin` ([ConeLaw](../lean/StarStickiness/ConeLaw.lean)), `cone_law_criterion` ([ConeLaw](../lean/StarStickiness/ConeLaw.lean)) | `integral_pieces`, `integral_lower` |
| Population ties (`thm:lawtie`) | `cone_law_tie` ([ConeEssential](../lean/StarStickiness/ConeEssential.lean)) | `cone_law_radii`, `cone_law_monotone`, `cone_law_nonincrease` |
| Uniform exclusion (`lem:exclusion`) | `exclusion_tests` ([ExclusionTests](../lean/StarStickiness/ExclusionTests.lean)) | `far_cost`, `near_cost`, `iid_exclusion` |
| Eventual membership (`thm:fanmean`) | `iid_fan_mean` ([FanMean](../lean/StarStickiness/FanMean.lean)) | `iid_incident`, `iid_local_sign`, `iid_score_sign`, `iid_delta_sign`, `iid_same` |
| One witness per cone (`thm:witness`) | `iid_witness` ([Persistence](../lean/StarStickiness/Persistence.lean)) |   |
| Point sample stickiness (`thm:fanunique`) | `iid_fan_unique` ([FanUnique](../lean/StarStickiness/FanUnique.lean)) | `iid_sharp`, `fan_unique_law`, `fan_unique_necessary`, `iid_strict_cone` |
| Perturbation criterion (`thm:perturb`) | `perturb_criterion` ([Growth](../lean/StarStickiness/Growth.lean)), `positive_perturbations` ([Neighbourhood](../lean/StarStickiness/Neighbourhood.lean)) | `sharp_growth`, `growth_perturbs`, `perturb_sharp`, `law_coercive`, `outer_margin` |
| Contamination and replacement budgets (`thm:budget`) | `constant_replacement` ([Admixture](../lean/StarStickiness/Admixture.lean)), `contamination` ([Admixture](../lean/StarStickiness/Admixture.lean)) | `law_upper` |
| Pull condition (`thm:pull`) | `iid_pull_criterion` ([Persistence](../lean/StarStickiness/Persistence.lean)) |   |
| Neighborhoods of laws (`thm:neighbourhood`) | `palm_translation`, `palm_breakdown` ([Neighbourhood](../lean/StarStickiness/Neighbourhood.lean)) | `pendant_direction` |
| Radial comparison (`lem:radial`) | See proof declarations | `positive_pieces`, `radial_pieces`, `positive_moments`, `radial_moments`, `radial_bound`, `radial_mean`, `radial_lower` |
| Variance inequality (`thm:variance`) | `variance_bound` ([Radial](../lean/StarStickiness/Radial.lean)), `finite_variance` ([Variance](../lean/StarStickiness/Variance.lean)), `variance_global` ([Variance](../lean/StarStickiness/Variance.lean)) |   |
| Finite families at a prescribed radius (`thm:sampling`) | `sampling_tests` ([Rate](../lean/StarStickiness/Rate.lean)) | `radial_tests` |
| Sampling error (`thm:risk`) | `sampling_bound` ([Risk](../lean/StarStickiness/Risk.lean)) | `lower_tail` |
| Projection (`lem:projection`) | `sample_exists` ([Projection](../lean/StarStickiness/Projection.lean)), `qp_certificate` ([Projection](../lean/StarStickiness/Projection.lean)) | `projection_ultra`, `projection_distance`, `projection_loss` |
| Active cuts (`lem:active`) | `active_iff_ray` ([Active](../lean/StarStickiness/Active.lean)), `active_zero` ([Modulus](../lean/StarStickiness/Modulus.lean)) | `away_max_active`, `max_transfer`, `low_partition` |
| Closure from seeds (`lem:closure`) | See proof declarations | `hull_spec`, `hull_minimal`, `seed_test` |
| Completion (`lem:completion`) | `completing_pairs_reduces_slope` ([Pairs](../lean/StarStickiness/Pairs.lean)) | `feasibleHull_cut`, `feasibleHull_active`, `enlarge_active`, `enlarge_slope` |
| Rooted optimality (`thm:criterion`) | `rooted_star_cut_criterion` ([Margins](../lean/StarStickiness/Margins.lean)), `optimal_iff_active` ([Candidate](../lean/StarStickiness/Candidate.lean)), `optimal_iff_ambient` ([Candidate](../lean/StarStickiness/Candidate.lean)), `population_criterion` ([LawCandidate](../lean/StarStickiness/LawCandidate.lean)), `population_ambient` ([LawCandidate](../lean/StarStickiness/LawCandidate.lean)) | `rooted_margin`, `partition_cuts`, `rooted_ambient` |
| Exact rooted margin (`thm:modulus`) | `sample_modulus` ([Modulus](../lean/StarStickiness/Modulus.lean)), `law_modulus` ([Modulus](../lean/StarStickiness/Modulus.lean)) |   |
| Flow certificate (`thm:allocation`) | `optimal_star_iff_balanced_allocation` ([Flow](../lean/StarStickiness/Flow.lean)), `optimal_iff_allocation` ([Candidate](../lean/StarStickiness/Candidate.lean)) | `allocation_ambient` |
| Rooted sample ties (`thm:ties`) | `nonunique_star_iff_closed_partition` ([Unique](../lean/StarStickiness/Unique.lean)), `positive_star_atom_implies_uniqueness` ([Unique](../lean/StarStickiness/Unique.lean)), `candidate_atom_gap` ([Candidate](../lean/StarStickiness/Candidate.lean)), `nonunique_candidate` ([Candidate](../lean/StarStickiness/Candidate.lean)), `competitor_test` ([Hull](../lean/StarStickiness/Hull.lean)) | `closed_nonincrease` |
| Rooted population ties (`thm:essential`) | `population_nonunique` ([Essential](../lean/StarStickiness/Essential.lean)), `population_test` ([Essential](../lean/StarStickiness/Essential.lean)) | `law_closed_ray` |
| Testing strictness and individual zeros (`thm:tight`) | `tight_cut` ([Tight](../lean/StarStickiness/Tight.lean)), `strict_test` ([Tight](../lean/StarStickiness/Tight.lean)), `persistent_test` ([Tight](../lean/StarStickiness/Tight.lean)) |   |
| Rooted resampling (`thm:iid`) | `iid_eventual` ([Stickiness](../lean/StarStickiness/Stickiness.lean)), `iid_unique` ([Stickiness](../lean/StarStickiness/Stickiness.lean)) |   |
| Orbit count (`lem:orbit`) | See proof declarations | `orbit_counts`, `minimum_average`, `orbit_cut`, `orbit_slope`, `pair_average` |
| Partition boundary (`lem:boundary`) | See proof declarations | `boundary_size`, `partition_orbit` |
| Exchangeable star margins (`thm:exchange`) | `exchangeable_ambient_star_margin` ([Population](../lean/StarStickiness/Population.lean)), `exchangeable_cut` ([Population](../lean/StarStickiness/Population.lean)), `exchangeable_sharp_margin` ([Population](../lean/StarStickiness/Population.lean)), `population_unique` ([Population](../lean/StarStickiness/Population.lean)), `exchangeable_partition` ([Exchangeable](../lean/StarStickiness/Exchangeable.lean)), `exchangeable_rooted_margin` ([Exchangeable](../lean/StarStickiness/Exchangeable.lean)) |   |
| Attainment (`thm:sharp`) | `extremal_orbit` ([Extremal](../lean/StarStickiness/Extremal.lean)) | `outlier_score`, `point_average` |
| Empirical star (`thm:strong`) | `eventual_empirical_star` ([Unique](../lean/StarStickiness/Unique.lean)), `ae_exchangeable_empirical` ([StrongLaw](../lean/StarStickiness/StrongLaw.lean)), `ae_rooted_empirical` ([Exchangeable](../lean/StarStickiness/Exchangeable.lean)) | `ae_empirical_slopes` |

## Scope and conventions

The main statements for iid sampling use a probability space, measurable observations with the specified law, and joint independence. The exchangeable empirical margins and the finite sampling bound need only pairwise independence. The cone score and essential-arc statements that use finite measures specialize to probability measures. Some comparison lemmas work without a support hypothesis. The rooted reduction requires ultrametric observations. The ambient margin with coefficient `E[R]/M` is an immediate corollary of the sharp bound with coefficient `2 E[R]/M` for squared loss.

The mathematical algorithm consists of the finite contact systems and their cost comparisons. Existence, finiteness, correctness, optimal radii and the entire mean set are proved in Lean. The implementation uses rational arithmetic with a primal and dual certificate search. Its running time, parsing, numeric examples, and the complexity of the flow implementation are outside the Lean claims. The identification of projective four-point classes with phylogenetic trees uses the tree metric theorem cited in the paper.

The stickiness tests answer whether a fixed projective tree itself persists as a mean or as the unique mean. They allow candidates on positive-dimensional faces. On the four-point space, a measurable translation coupling with prescribed displacement and a loss comparison for distant contaminants rule out point stability on Wasserstein and total variation neighborhoods. Lean proves the displacement, translated optimum and contamination inequalities directly. The metric consequences use the definitions of the distances between laws. Questions about an estimator moving within a prescribed face and about full limiting distributions remain separate.

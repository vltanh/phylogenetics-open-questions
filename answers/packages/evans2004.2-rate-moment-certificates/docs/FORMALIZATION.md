# Formalization map

The [statement table](theorem-map.tsv) links the [paper](paper.pdf) to the [Challenge](../lean/palomar/RateMoment/Challenge.lean) and [Solution](../lean/palomar/RateMoment/Solution.lean). The [proof routes](paper_routes.tsv) list the numbered dependencies of each proof.

## Representation

* [TripodDefs](../lean/RateMoment/TripodDefs.lean) defines the Neyman transition, conditional table after summing the hidden bit, weighted averages and the ordered nodes. The argument of an edge transition is twice its physical length. A positive law requires positive rates at each positive mass.
* [LawDefs](../lean/RateMoment/LawDefs.lean) defines the table by integration over a probability measure on the real line supported almost surely on positive rates. The classification compares laws under which the supplied moments and the feature are integrable. [Embed](../lean/RateMoment/Embed.lean) specializes this assertion to weighted point masses.
* [GridDefs](../lean/RateMoment/GridDefs.lean) defines the bit grid, signed product weights and the adjustment. The construction uses a degree parameter one higher than the number of supplied positive-order moments to preserve the mean when no moments are supplied.
* [Padding](../lean/RateMoment/Padding.lean) realizes each vanishing signed test by differences of probability laws with a common extra atom. [Separation](../lean/RateMoment/Separation.lean) uses the tables at arguments 6 and 4 to reduce all fixed transform conditions to the sister-pair node. Linear factorization on finitely supported functions gives a linear functional on the vector of powers and the fixed transform. [Laws](../lean/RateMoment/Laws.lean) expands it in coordinates for integration.
* [StatisticDefs](../lean/RateMoment/StatisticDefs.lean) defines the finite-support flag, optional constraint on the mean and second moment, and identification by equality of tables and supplied moments. Only positive laws belong to these classes. Function arguments outside the stated domains have no effect on the comparisons.
* [PointMass](../lean/RateMoment/PointMass.lean) detects constant rates by variance and [EdgeClasses](../lean/RateMoment/EdgeClasses.lean) uses local constancy to classify edge statistics. The value at exponent argument 4 corresponds to physical length 1.
* [ProbePair](../lean/RateMoment/ProbePair.lean) varies an unobserved argument at a fixed edge. [Smoothing](../lean/RateMoment/Smoothing.lean) links laws after adding a common finite component. [Statistics](../lean/RateMoment/Statistics.lean) takes a right limit in a Hausdorff space. The factor map need only be defined on attained summaries and can be extended arbitrarily elsewhere.
* [Discontinuity](../lean/RateMoment/Discontinuity.lean) separates point masses from other laws. [TransformPair](../lean/RateMoment/TransformPair.lean) and [Residual](../lean/RateMoment/Residual.lean) realize the residual contrasts at 4 and 8 when no other data are supplied. [AllStatistics](../lean/RateMoment/AllStatistics.lean) classifies arbitrary law statistics in that setting.
* [InverseLevel](../lean/RateMoment/InverseLevel.lean) constructs an interval of arguments where laws with the same known edge, table and moments attain a prescribed contrast. Strict decrease gives uniqueness of the inverse for each law.
* [Defs](../lean/RateMoment/Defs.lean) uses finite mean-one nonnegative mixtures for the inverse certificates. In [Sharp](../lean/RateMoment/Sharp.lean) the Boolean flag selects between permitting zero rates and requiring positive rates.

## Scope

The classifications quantify over all pairs sharing the supplied moment information. The clock witnesses choose a law for each prescribed noncollision edge. The inverse-level witnesses choose a table for the prescribed edge and level. The statements do not require ambiguity for each attainable table. Separate single-contrast intervals need not be feasible for a full table. The executable endpoint enclosures and regression checks are outside the Lean theorem statements.

## Correspondence

| Paper label | Target | Proof module | Content |
|---|---|---|---|
| `prop:readout` | `tripod_iff` | [Tripod](../lean/RateMoment/Tripod.lean) | Finite tripod data are equivalent to the node values. |
| `prop:readout` | `law_tripod_iff` | [Laws](../lean/RateMoment/Laws.lean) | The readout equivalence holds for probability measures. |
| `prop:order` | `clock_comparison` | [Tripod](../lean/RateMoment/Tripod.lean) | The sister-pair contrast orders the edge against the collision. |
| `prop:order` | `law_clock_comparison` | [Laws](../lean/RateMoment/Laws.lean) | The same comparison holds for arbitrary positive rate laws. |
| `lem:mask` | `signed_moment` | [Masks](../lean/RateMoment/Masks.lean) | The signed product cancels every supplied moment. |
| `lem:mask` | `response_off` | [Masks](../lean/RateMoment/Masks.lean) | The signed product kills each other transform. |
| `lem:mask` | `response_nonzero` | [Masks](../lean/RateMoment/Masks.lean) | Its own node response is nonzero. |
| `thm:transform` | `transform_neighborhood` | [Local](../lean/RateMoment/Local.lean) | Nearby transform arguments can be matched while preserving moments. |
| `thm:local` | `tripod_neighborhood` | [Local](../lean/RateMoment/Local.lean) | The full table stays fixed along an interval of edges. |
| `thm:feature` | `identified_iff` | [Features](../lean/RateMoment/Features.lean) | Uniformly identified expectations on finite positive mixtures. |
| `thm:feature` | `identified_capped_iff` | [Features](../lean/RateMoment/Features.lean) | The characterization persists with fixed mean and a second-moment cap. |
| `thm:feature` | `identified_laws_iff` | [Laws](../lean/RateMoment/Laws.lean) | Identified expectations on arbitrary positive probability laws. |
| `cor:fixed` | `laplace_feature_iff` | [Features](../lean/RateMoment/Features.lean) | The fixed sister-pair transform is the only universally identified positive node. |
| `prop:envelope` | `correlation_lower` | [Bounds](../lean/RateMoment/Bounds.lean) | Ordinary exponential lower bound. |
| `prop:envelope` | `slope_lower` | [Bounds](../lean/RateMoment/Bounds.lean) | The size-biased lower bound controls the inverse. |
| `prop:envelope` | `correlation_upper` | [Bounds](../lean/RateMoment/Bounds.lean) | Sharp upper envelope. |
| `prop:envelope` | `correlation_upper_strict` | [Bounds](../lean/RateMoment/Bounds.lean) | Strict upper bound for positive rates. |
| `prop:envelope` | `strict_lower` | [Sharp](../lean/RateMoment/Sharp.lean) | Strict lower bound at nontrivial variance. |
| `thm:clock` | `clock_identified_iff` | [Local](../lean/RateMoment/Local.lean) | Characterization of universal edge recovery with a cap. |
| `thm:clock` | `law_clock_iff` | [Laws](../lean/RateMoment/Laws.lean) | Universal edge recovery for arbitrary positive laws. |
| `prop:atom` | `cap_one_dirac` | [PointMass](../lean/RateMoment/PointMass.lean) | A unit cap forces the common rate to be one. |
| `prop:atom` | `point_mass_iff` | [PointMass](../lean/RateMoment/PointMass.lean) | The second transform contrast detects exactly the point masses. |
| `prop:atom` | `point_mass_recovery` | [PointMass](../lean/RateMoment/PointMass.lean) | At a point mass the joint table determines both parameters. |
| `thm:edge` | `edge_identified_iff` | [EdgeClasses](../lean/RateMoment/EdgeClasses.lean) | Edge statistics are constant on either side of the collision unless the cap is one. |
| `lem:bridge` | `separating_pair` | [ProbePair](../lean/RateMoment/ProbePair.lean) | At a fixed edge, any positive argument outside the observed nodes can vary. |
| `lem:bridge` | `bridge_pair` | [ProbePair](../lean/RateMoment/ProbePair.lean) | Two finite laws agreeing at the nodes for six can differ at eight. |
| `thm:smooth` | `smoothed_identification` | [Smoothing](../lean/RateMoment/Smoothing.lean) | A common finite mixture component gives exact agreement for any identified statistic. |
| `thm:statistic` | `statistic_identified_iff` | [Statistics](../lean/RateMoment/Statistics.lean) | A mixture-continuous statistic is identified exactly when it factors through the summary. |
| `prop:boundary` | `constant_rate_identified` | [Discontinuity](../lean/RateMoment/Discontinuity.lean) | The joint table always detects a constant rate. |
| `prop:boundary` | `constant_rate_witness` | [Discontinuity](../lean/RateMoment/Discontinuity.lean) | The fixed transform alone cannot detect a constant rate. |
| `prop:boundary` | `constant_rate_discontinuous` | [Discontinuity](../lean/RateMoment/Discontinuity.lean) | The identified indicator fails continuity along mixtures without supplied moments. |
| `lem:open` | `strict_transform_pair` | [TransformPair](../lean/RateMoment/TransformPair.lean) | At a nonconstant rate the observed transform pair at the collision is interior. |
| `lem:open` | `realize_transform_pair` | [TransformPair](../lean/RateMoment/TransformPair.lean) | Every interior transform pair is attained by a finite positive law. |
| `thm:all` | `arbitrary_statistic_iff` | [AllStatistics](../lean/RateMoment/AllStatistics.lean) | With no moment data, the fixed contrast and the point-mass test suffice. |
| `thm:image` | `attainable_iff` | [Main](../lean/RateMoment/Main.lean) | Exact nonnegative image for a moment cap. |
| `thm:image` | `positive_attainable_iff` | [Main](../lean/RateMoment/Main.lean) | Exact positive image for a moment cap. |
| `thm:image` | `moment_one_iff` | [Main](../lean/RateMoment/Main.lean) | Unit second-moment cap forces the lower endpoint. |
| `thm:image` | `attainable_mono` | [Main](../lean/RateMoment/Main.lean) | Feasibility persists under a larger cap. |
| `thm:exact` | `exact_second_iff` | [Sharp](../lean/RateMoment/Sharp.lean) | Exact second moment removes the nontrivial lower endpoint. |
| `thm:exact` | `two_rates` | [Sharp](../lean/RateMoment/Sharp.lean) | A feasible contrast needs at most two rates. |
| `thm:level` | `inverse_level_interval` | [InverseLevel](../lean/RateMoment/InverseLevel.lean) | A fixed table and edge allow an interval of inverse arguments at any prescribed level. |
| `thm:times` | `length_region_iff` | [Main](../lean/RateMoment/Main.lean) | Closed or unbounded length interval. |
| `thm:times` | `positive_length_iff` | [Sharp](../lean/RateMoment/Sharp.lean) | Strict upper endpoint for positive rates. |
| `thm:noise` | `noisy_attainable_iff` | [Main](../lean/RateMoment/Main.lean) | Exact observation-error certificate. |
| `thm:conditioning` | `inverse_error_bound` | [Bounds](../lean/RateMoment/Bounds.lean) | Inverse error on a bounded time horizon. |
| `thm:conditioning` | `optimal_local_condition` | [Main](../lean/RateMoment/Main.lean) | The maximal local inverse condition is attained. |
| `cor:error` | `inverse_error_with_law_mismatch` | [Main](../lean/RateMoment/Main.lean) | Separate model and observation errors. |
| `prop:binary` | `binary_contrast_valid` | [Main](../lean/RateMoment/Main.lean) | The binary observation probabilities recover the contrast. |
| `prop:nonuniform` | `arbitrarily_close_readouts` | [Main](../lean/RateMoment/Main.lean) | The mean alone gives no uniform inverse bound. |
| `prop:nonuniform` | `positive_close_readouts` | [Sharp](../lean/RateMoment/Sharp.lean) | Positive rates suffice for nonuniformity. |

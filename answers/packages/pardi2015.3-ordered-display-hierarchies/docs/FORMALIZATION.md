# Formalization map

The namespace is `OrderedDisplays`. The [statement table](theorem-map.tsv) gives the manuscript locator, proof module, full declaration name and Challenge name in [Comparator order](../lean/palomar/OrderedDisplays/comparator.json). The [audit report](REPORT.md) records the exact scope of the correspondence.

## Decision hierarchies

[Defs](../lean/OrderedDisplays/Defs.lean) defines `Hierarchy`, `Valid`, `Same`, `marginal` and `joint`. At a fork, `p` gives the stationary mass of the left child and `rho` the nonconstant eigenvalue. `Valid` enforces the signed switch inequalities and distinct terminal labels. `Same.swap` exchanges a pair of children and replaces `p` by its complement.

| Paper label | Proof | Argument |
| --- | --- | --- |
| `lem:binary` | [Independent](../lean/OrderedDisplays/Independent.lean), [Hidden](../lean/OrderedDisplays/Hidden.lean) | `binary_stationary` checks powers, stochasticity and invariance. `binary_invertible` gives injectivity. `experiment_properties` and `experiment_size` lift these formulas through products. `marginal_experiment` and `joint_experiment` justify the recursive display probabilities. |
| `lem:spectrum` | [Shape](../lean/OrderedDisplays/Shape.lean), [Spectrum](../lean/OrderedDisplays/Spectrum.lean) | `smallest_exponential_base` groups coinciding bases and isolates the strict minimum in absolute value, with a bound in terms of depth. |
| `thm:pair` | [Colors](../lean/OrderedDisplays/Colors.lean), [Reconstruction](../lean/OrderedDisplays/Reconstruction.lean) | `adjacent_colors` and `root_eq` force root alignment. `child_agreement` removes the common return factor. `two_lags` uses off-diagonals at odd `m` and `2m`, with `m > 1` or positive one-step holding on one side. `finite_hierarchy_reconstruction` gives the depth-based bound, using `shallow` for depth at most one. |
| `prop:one` | [S10](../lean/OrderedDisplays/S10.lean) | `lag_one_collision` supplies positive switches with different decision orders and identical lag-one tables. |

## Hidden states and site distributions

[Process](../lean/OrderedDisplays/Process.lean) defines the hidden product experiment and real-valued word laws. A state carries an assignment for every switch, including switches its output does not inspect. The emission vector depends on the state. Different states may emit the same vector.

| Paper label | Proof | Argument |
| --- | --- | --- |
| `thm:emissions` | [Window](../lean/OrderedDisplays/Window.lean), [Transfer](../lean/OrderedDisplays/Transfer.lean) | `window_stop` bounds stabilization of likelihood spans. Invertibility separates diagonal emission operators from the transition. `isolate` constructs the indicator of a selected vector. `zero_signal` and `emission_lift` pass from short words to arbitrary product tests using a signed disjoint union. |
| `thm:site` | [Sites](../lean/OrderedDisplays/Sites.lean) | `site_reconstruction` applies vector indicators and constant tests at skipped sites. `bounded_site_reconstruction` takes an upper bound on the terminal counts. |

## Graphs, displays and conditional events

[NetworkModel](../lean/OrderedDisplays/NetworkModel.lean) stores each weighted arc by target, optional parent and length. A missing parent denotes the root. Routes run backwards in a list. An initial segment in the paper is therefore a list suffix. A key is a taxon paired with its root distance. `Display` is a relation on keys and real thresholds. `Co` requires compatible routes with a common prefix reaching that threshold.

| Paper label | Proof | Argument |
| --- | --- | --- |
| `thm:skeleton` | [Routes](../lean/OrderedDisplays/Routes.lean), [Connectivity](../lean/OrderedDisplays/Connectivity.lean), [Skeleton](../lean/OrderedDisplays/Skeleton.lean) | `complete_of_clear` extends compatible prefixes. `common_linked` and `linked_common` identify common-prefix lengths by connectivity. `transfer_length` locates every marked depth. |
| `thm:skeleton` | [Matching](../lean/OrderedDisplays/Matching.lean), [Meetings](../lean/OrderedDisplays/Meetings.lean), [Folding](../lean/OrderedDisplays/Folding.lean) | `transfer_conflict` and `first_transfer` locate minimal conflicting prefixes. `splice_match` and `transfer_endpoint` propagate identifications through continuations. `intrinsic_profiles` distinguishes vertices. |
| `thm:skeleton` | [Registry](../lean/OrderedDisplays/Registry.lean) | `transfer_edge` identifies adjacent marked depths and their difference. `intrinsic_skeleton` compares the graphs under their natural names. `skeleton_reconstruction` gives graph equality in registered coordinates. |
| `thm:network` | [Observation](../lean/OrderedDisplays/Observation.lean), [Cylinder](../lean/OrderedDisplays/Cylinder.lean), [NetworkRecovery](../lean/OrderedDisplays/NetworkRecovery.lean) | `graph_eq` reads support from display laws. `observed_iff` tests a selected terminal segment. `extract_single` and `extract_pair` remove the segment probabilities, positive by `single_positive` and `lagged_positive`. `ordered_network` yields a bijection of nonroot vertices preserving their tags and parameterized trees. |
| `cor:sites` | [Tensor](../lean/OrderedDisplays/Tensor.lean), [NetworkRecovery](../lean/OrderedDisplays/NetworkRecovery.lean) | `Net.stationary`, `Net.invertible` and `Net.size` control the product chain. `network_sites` uses a shared decoder on conditional distributions. |
| `thm:marker` | [MutationModel](../lean/OrderedDisplays/MutationModel.lean), [Signals](../lean/OrderedDisplays/Signals.lean), [Moments](../lean/OrderedDisplays/Moments.lean), [Decode](../lean/OrderedDisplays/Decode.lean), [Marker](../lean/OrderedDisplays/Marker.lean) | `tracks_exist` supplies selected routes when the taxa are covered. `path_product` and `overlap_product` reduce products of edge signs to attenuations. `read_display` constructs the decoder for `symmetric_network_sites`. `marker_max` and `marker_le` recover the positive reference attenuation in `unknown_marker`. |

## Figure S10 and the obstruction

| Paper label | Proof | Argument |
| --- | --- | --- |
| `thm:det` | [S10](../lean/OrderedDisplays/S10.lean) | `figure_S10_lag_separation` matches the stationary weights and separates a direct event from a conjunction by the covariance determinant. |
| `lem:tripod` | [QuartetModel](../lean/OrderedDisplays/QuartetModel.lean), [Signs](../lean/OrderedDisplays/Signs.lean), [Quartets](../lean/OrderedDisplays/Quartets.lean) | `b_moment` and `a_moment` compute pair moments under independent signs. `Tripod.distinct` identifies the attachment arm across different tripods. |
| `prop:rank` | [S10](../lean/OrderedDisplays/S10.lean), [Quartets](../lean/OrderedDisplays/Quartets.lean) | `left_inverse` gives a linear inverse on every positive tripod. `pair_formula` identifies the matrix expression with the hidden-chain expectation. `deconvolve_pair_law` and `pair_separation` transport lag separation to site pairs. |
| `prop:error` | [ThreeSites](../lean/OrderedDisplays/ThreeSites.lean) | `determinant_error` bounds perturbations of the covariance determinant by four times the largest entry error. The use of Chebyshev's inequality for a stationary sample is a manuscript application. |
| `thm:sharp` | [Contrasts](../lean/OrderedDisplays/Contrasts.lean), [Observed](../lean/OrderedDisplays/Observed.lean), [RecoverPairs](../lean/OrderedDisplays/RecoverPairs.lean), [ThreeSites](../lean/OrderedDisplays/ThreeSites.lean) | `sharp_separation` uses the product of the observed signs and the common arm correlations to isolate each attachment up to a positive factor. `sharp_collision` gives equal word laws through length two on a shared tripod. |
| `thm:figure` | [Quartets](../lean/OrderedDisplays/Quartets.lean) | `figure_sites` gives a distinguishing word of length below eight, allowing different unknown emissions and switch parameters. |
| `prop:tie` | [TriangleModel](../lean/OrderedDisplays/TriangleModel.lean), [Triangle](../lean/OrderedDisplays/Triangle.lean) | `different_child` identifies the reticulate taxon. `tied_paths` exhibits distinct routes of equal length. `same_view` is equality of the full rooted display in each state, implying `same_ordered_law` for any common display-dependent emissions. |

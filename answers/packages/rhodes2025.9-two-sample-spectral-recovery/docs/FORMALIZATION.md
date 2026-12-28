# Formalization of the repeated-sample criteria

[Manuscript](paper.pdf) · [TeX](paper.tex) · [Challenge](../lean/palomar/SpectralRecovery/Challenge.lean) · [Solution](../lean/palomar/SpectralRecovery/Solution.lean) · [Comparator](../lean/palomar/SpectralRecovery/comparator.json)

## Reading the statements

Each target in the table has the prefix `SpectralRecoveryChallenge.` in the exports. The [declaration map](theorem-map.tsv) gives its full library name. [Numbered proof references](paper_routes.tsv) are checked against the dependencies obtained by following Lean proof bodies through helper declarations. A shared label groups the components of one numbered result.

* [Dated](../lean/SpectralRecovery/Schedule.lean) is the chronological single-leaf population graph. It records edge endpoints, a unique stem, the positive wait intervals and the event incident at each positive age. The input fixes neither diagonal masses nor a spectral decomposition. The recursion computes the pair state, flux and normalized density. The population interpretation comes from the exponential merger and routing rules. Distinct event ages and strictly positive durations apply to this pair reconstruction.
* [Observation](../lean/SpectralRecovery/Observation.lean) defines the time law, masks, signed jumps, trackability and first contacts. Integration, continuous moment uniqueness, jump inversion, finite filters, scaled graphs and the one-sided comparison are Lean results. The paper identifies the exterior path profiles and explains how a recovered single-leaf graph receives its labels. Prony inversion and the Hoeffding estimate are background calculations.
* [Funnel](../lean/SpectralRecovery/Funnel.lean) and [SwitchData](../lean/SpectralRecovery/SwitchData.lean) encode explicit networks, probabilities and path records. [SiteData](../lean/SpectralRecovery/SiteData.lean) defines the nucleotide signs, calendars and exceptional waiting integrals. Lean checks the lists, degree and cycle certificates, path weights, involutions, duration sums, waiting integrals and strict score inequality. The paper explains biconnectivity, route coupling, the cancellation of histories before age one, and the reduction to the calendar expressions.
* [MarkedData](../lean/SpectralRecovery/MarkedData.lean) defines a history expansion as ordered waiting convolutions cut at a marked merger. The paper obtains those histories and their size bounds by conditioning on the discrete coalescent states. The Lean argument gives the exponential expansion, positive-shift fractions, finite rectangular extension and uniqueness of the joint pushforward measure. The conditional score functions start from the Jukes–Cantor probabilities.
* [PacketData](../lean/SpectralRecovery/PacketData.lean) and [LayerData](../lean/SpectralRecovery/LayerData.lean) encode the common-route and packet densities. A layer vertex is a population in a particular epoch. The variables in a prefix density are labelled merger times. Lean proves the waiting-factor identity, packet sizing and sorting, occupancy inversion, grouped coefficients, transition powers and the marked isomorphism. The manuscript constructs packet designs by selecting paths through the positive entries. It derives the density from independent lineage transitions, supplies the finite label bounds and interprets the layered system in the four-taxon network.
* [Reading](../lean/SpectralRecovery/Reading.lean) specifies a common measurable event in pair-contrast space with its prefix probabilities computed separately under each graph. The [sequence theorems](../lean/SpectralRecovery/JointLayers.lean) assume these readings and the history expansions. Equality of the finite score grid then implies equality of the common-route masses or an isomorphism of the independent-inheritance layers. The biological realization of the input readings and the converse coupling are manuscript arguments.

## Proof locations

| Paper label | Target | Lean module |
| --- | --- | --- |
| `lem:kernels` | `split_kernel_total` | [Kernel](../lean/SpectralRecovery/Kernel.lean) |
| `lem:kernels` | `merge_kernel_total` | [Kernel](../lean/SpectralRecovery/Kernel.lean) |
| `lem:kernels` | `split_mask_is_identity` | [Kernel](../lean/SpectralRecovery/Kernel.lean) |
| `lem:kernels` | `merge_mask_is_identity` | [Kernel](../lean/SpectralRecovery/Kernel.lean) |
| `lem:visibility` | `evolved_invariants` | [Kernel](../lean/SpectralRecovery/Kernel.lean) |
| `lem:visibility` | `evolved_hybrid_diagonals` | [Kernel](../lean/SpectralRecovery/Kernel.lean) |
| `lem:visibility` | `persistent_diagonal` | [History](../lean/SpectralRecovery/History.lean) |
| `lem:visibility` | `records_from_reachable_births_valid` | [History](../lean/SpectralRecovery/History.lean) |
| `lem:visibility` | `density_from_actual_histories` | [History](../lean/SpectralRecovery/History.lean) |
| `lem:run` | `evolved` | [Run](../lean/SpectralRecovery/Run.lean) |
| `lem:run` | `persists` | [Run](../lean/SpectralRecovery/Run.lean) |
| `lem:run` | `hazard_density` | [Run](../lean/SpectralRecovery/Run.lean) |
| `lem:run` | `probability` | [Balance](../lean/SpectralRecovery/Balance.lean) |
| `lem:spectrum` | `finite_power_coefficients_unique` | [Spectrum](../lean/SpectralRecovery/Spectrum.lean) |
| `lem:spectrum` | `finite_exp_coefficients_unique_fintype` | [Spectrum](../lean/SpectralRecovery/Spectrum.lean) |
| `lem:linked` | `jc_pair_match_marginal` | [SequenceObservation](../lean/SpectralRecovery/SequenceObservation.lean) |
| `lem:linked` | `linked_score_moment` | [SequenceObservation](../lean/SpectralRecovery/SequenceObservation.lean) |
| `lem:linked` | `conditional_laplace_sample` | [SequenceObservation](../lean/SpectralRecovery/SequenceObservation.lean) |
| `lem:linked` | `pattern_score_bound` | [SequenceObservation](../lean/SpectralRecovery/SequenceObservation.lean) |
| `lem:linked` | `mask_moments` | [Blocks](../lean/SpectralRecovery/Blocks.lean) |
| `lem:integral` | `edge_sample_integral_formula` | [SequenceLaplace](../lean/SpectralRecovery/SequenceLaplace.lean) |
| `lem:integral` | `edge_power_integral` | [Integration](../lean/SpectralRecovery/Integration.lean) |
| `lem:integral` | `profile_power_integral` | [Integration](../lean/SpectralRecovery/Integration.lean) |
| `lem:moments` | `continuous_moments` | [Moment](../lean/SpectralRecovery/Moment.lean) |
| `lem:moments` | `clock_moment_unique` | [Moment](../lean/SpectralRecovery/Moment.lean) |
| `lem:moments` | `all_samples_profile` | [Blocks](../lean/SpectralRecovery/Blocks.lean) |
| `thm:invariant` | `time_iff_spectrum` | [Jumps](../lean/SpectralRecovery/Jumps.lean) |
| `thm:invariant` | `same_rates` | [Support](../lean/SpectralRecovery/Support.lean) |
| `thm:tracking` | `separated_profiles_identifiable` | [Recovery](../lean/SpectralRecovery/Recovery.lean) |
| `thm:tracking` | `model_derived_profiles_identifiable` | [History](../lean/SpectralRecovery/History.lean) |
| `thm:tracking` | `tracked_identification` | [Tracking](../lean/SpectralRecovery/Tracking.lean) |
| `lem:decode` | `recovered_incidence` | [Recovery](../lean/SpectralRecovery/Recovery.lean) |
| `lem:decode` | `boundary_mass_from_amplitude` | [Hybrid](../lean/SpectralRecovery/Hybrid.lean) |
| `lem:decode` | `diagonal_ratio_inverse` | [Hybrid](../lean/SpectralRecovery/Hybrid.lean) |
| `lem:decode` | `pair_inheritance_injective` | [Hybrid](../lean/SpectralRecovery/Hybrid.lean) |
| `lem:decode` | `decode_iff` | [Identification](../lean/SpectralRecovery/Identification.lean) |
| `thm:time` | `time_identification` | [Identification](../lean/SpectralRecovery/Identification.lean) |
| `cor:assembly` | `leafwise_geometry_assembly` | [Assembly](../lean/SpectralRecovery/Assembly.lean) |
| `cor:jets` | `at_most_three_rate_jump_detected` | [Assembly](../lean/SpectralRecovery/Assembly.lean) |
| `lem:mixing` | `full_support` | [Mixing](../lean/SpectralRecovery/Mixing.lean) |
| `lem:jump` | `split_jump` | [Boundaries](../lean/SpectralRecovery/Boundaries.lean) |
| `lem:jump` | `join_jump` | [Boundaries](../lean/SpectralRecovery/Boundaries.lean) |
| `thm:detection` | `hybrid_detection` | [Detection](../lean/SpectralRecovery/Detection.lean) |
| `thm:detection` | `merge_detection` | [Detection](../lean/SpectralRecovery/Detection.lean) |
| `thm:detection` | `same_size` | [Support](../lean/SpectralRecovery/Support.lean) |
| `thm:fiber` | `same_records` | [FiniteFiber](../lean/SpectralRecovery/FiniteFiber.lean) |
| `thm:fiber` | `finite_fiber` | [FiniteFiber](../lean/SpectralRecovery/FiniteFiber.lean) |
| `lem:clearing` | `clearing_identity` | [SequenceLaplace](../lean/SpectralRecovery/SequenceLaplace.lean) |
| `lem:filter` | `factors_zero_of_prefix` | [SequenceRecurrence](../lean/SpectralRecovery/SequenceRecurrence.lean) |
| `lem:filter` | `bounded_endpoint_zero` | [SequenceRecurrence](../lean/SpectralRecovery/SequenceRecurrence.lean) |
| `lem:filter` | `finite_profile_laplace_extension` | [SequenceLaplace](../lean/SpectralRecovery/SequenceLaplace.lean) |
| `lem:filter` | `grouped_determination` | [SharedFilters](../lean/SpectralRecovery/SharedFilters.lean) |
| `thm:masks` | `fixed_mask_profile` | [SharedFilters](../lean/SpectralRecovery/SharedFilters.lean) |
| `thm:masks` | `masks_iff_spectrum` | [Jumps](../lean/SpectralRecovery/Jumps.lean) |
| `cor:block` | `block_identification` | [Identification](../lean/SpectralRecovery/Identification.lean) |
| `cor:block` | `mask_event_ages` | [Detection](../lean/SpectralRecovery/Detection.lean) |
| `cor:clock` | `rescaled_edge_sample` | [SequenceLaplace](../lean/SpectralRecovery/SequenceLaplace.lean) |
| `cor:clock` | `scale_mask` | [Clock](../lean/SpectralRecovery/Clock.lean) |
| `cor:clock` | `unknown_clock` | [Clock](../lean/SpectralRecovery/Clock.lean) |
| `cor:exterior` | `cross_profile` | [Contact](../lean/SpectralRecovery/Contact.lean) |
| `cor:exterior` | `first_contact` | [Contact](../lean/SpectralRecovery/Contact.lean) |
| `lem:tags` | `birth_embedding` | [Minimal](../lean/SpectralRecovery/Minimal.lean) |
| `thm:minimal` | `minimal_identification` | [Rigidity](../lean/SpectralRecovery/Rigidity.lean) |
| `cor:onesided` | `mixing_identification` | [Rigidity](../lean/SpectralRecovery/Rigidity.lean) |
| `cor:onesided` | `mixing_block` | [Rigidity](../lean/SpectralRecovery/Rigidity.lean) |
| `lem:witness` | `witnesses` | [Witness](../lean/SpectralRecovery/Witness.lean) |
| `thm:collapse` | `common_collapse` | [Funnels](../lean/SpectralRecovery/Funnels.lean) |
| `thm:collapse` | `common_examples` | [Funnels](../lean/SpectralRecovery/Funnels.lean) |
| `thm:collapse` | `pulse_all_samples` | [Funnels](../lean/SpectralRecovery/Funnels.lean) |
| `lem:switchgraph` | `graph_checks` | [Switch](../lean/SpectralRecovery/Switch.lean) |
| `thm:switchedpair` | `pair_indistinguishable` | [Switch](../lean/SpectralRecovery/Switch.lean) |
| `thm:switchedtriple` | `triple_distinguishable` | [Switch](../lean/SpectralRecovery/Switch.lean) |
| `lem:triplecontrast` | `triple_contrast` | [TripleData](../lean/SpectralRecovery/TripleData.lean) |
| `cor:linkedtriple` | `linked_triple` | [TripleData](../lean/SpectralRecovery/TripleData.lean) |
| `lem:path` | `rate_drop` | [Paths](../lean/SpectralRecovery/Paths.lean) |
| `lem:path` | `path_expansion` | [Paths](../lean/SpectralRecovery/Paths.lean) |
| `thm:axis` | `axis_fractions` | [Windows](../lean/SpectralRecovery/Windows.lean) |
| `thm:axis` | `axis_identification` | [Axes](../lean/SpectralRecovery/Axes.lean) |
| `thm:grid` | `grid_identification` | [Axes](../lean/SpectralRecovery/Axes.lean) |
| `thm:joint` | `scores_iff_law` | [Joint](../lean/SpectralRecovery/Joint.lean) |
| `thm:joint` | `joint_identification` | [Joint](../lean/SpectralRecovery/Joint.lean) |
| `lem:signs` | `site_score` | [SiteGraph](../lean/SpectralRecovery/SiteGraph.lean) |
| `lem:sitegroups` | `mode_calendar` | [SiteGraph](../lean/SpectralRecovery/SiteGraph.lean) |
| `lem:score` | `term_formula` | [Signal](../lean/SpectralRecovery/Signal.lean) |
| `thm:site` | `one_site` | [Signal](../lean/SpectralRecovery/Signal.lean) |
| `lem:tensor` | `box_coefficients` | [Tensor](../lean/SpectralRecovery/Tensor.lean) |
| `lem:tensor` | `power_coefficients` | [Tensor](../lean/SpectralRecovery/Tensor.lean) |
| `lem:telescope` | `waiting_product` | [JointLayers](../lean/SpectralRecovery/JointLayers.lean) |
| `thm:commonpath` | `common_path` | [CommonPath](../lean/SpectralRecovery/CommonPath.lean) |
| `lem:packing` | `packet_sizes` | [Packing](../lean/SpectralRecovery/Packing.lean) |
| `lem:packing` | `adjacent_sizes` | [Packing](../lean/SpectralRecovery/Packing.lean) |
| `lem:packing` | `packet_order` | [Packing](../lean/SpectralRecovery/Packing.lean) |
| `lem:occupancy` | `load_classes` | [Loads](../lean/SpectralRecovery/Loads.lean) |
| `lem:occupancy` | `slope_load` | [Loads](../lean/SpectralRecovery/Loads.lean) |
| `lem:select` | `selected_placements` | [Placement](../lean/SpectralRecovery/Placement.lean) |
| `lem:select` | `trial_coefficient` | [Trials](../lean/SpectralRecovery/Trials.lean) |
| `lem:select` | `observed_trials` | [Trials](../lean/SpectralRecovery/Trials.lean) |
| `thm:transitions` | `matched_transitions` | [Transition](../lean/SpectralRecovery/Transition.lean) |
| `thm:layers` | `recover_layers` | [Layers](../lean/SpectralRecovery/Layers.lean) |
| `thm:readout` | `sequence_curves` | [JointLayers](../lean/SpectralRecovery/JointLayers.lean) |
| `thm:readout` | `sequence_layers` | [JointLayers](../lean/SpectralRecovery/JointLayers.lean) |

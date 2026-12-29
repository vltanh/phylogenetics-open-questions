# Correspondence between the paper and Lean

The [manuscript](paper.tex) and [formalization manifest](../lean/palomar/IndependentSwitching/formalization.yaml) use the same labels. Each row maps a numbered argument to its source declarations. The [target map](../checks/target-map.json) connects them to the `IndependentSwitchingChallenge` statements in [Challenge](../lean/palomar/IndependentSwitching/Challenge.lean) and [Solution](../lean/palomar/IndependentSwitching/Solution.lean). The declaration audit checks the proofs and their dependencies.

| Paper argument | Source | Declarations |
| --- | --- | --- |
| Resolution recursion (`lem:resolution`) | [Mutation](../lean/IndependentSwitching/Mutation.lean) | `resolution_affine`, `resolution_signal` |
| Path contrast (`lem:path`) | [Mutation](../lean/IndependentSwitching/Mutation.lean) | `path_channel_total`, `path_channel_contrast`, `pair_law_contrast` |
| Recognizing a reduction (`lem:tests`) | [Histories](../lean/IndependentSwitching/Histories.lean) | `pair_kind_test`, `pair_signal_pos`, `hybrid_orientation` |
| Ordered history uniqueness (`thm:unique`) | [Histories](../lean/IndependentSwitching/Histories.lean) | `ordered_history_unique` |
| A finite exceptional set (`thm:generic`) | [Separation](../lean/IndependentSwitching/Separation.lean) | `pair_polynomial`, `generic_history_recovery` |
| A finite exceptional set (`thm:generic`) | [Mutation](../lean/IndependentSwitching/Mutation.lean) | `single_site_history_recovery` |
| Explicit interval (`thm:radix`) | [Radix](../lean/IndependentSwitching/Radix.lean) | `radial_extension`, `explicit_history_recovery` |
| Rational fidelity (`thm:rational`) | [Radix](../lean/IndependentSwitching/Radix.lean) | `rational_extension`, `rational_history_recovery`, `rational_mass_collision` |
| Calibration from conditional emissions (`thm:unknown`) | [Calibration](../lean/IndependentSwitching/Calibration.lean) | `unknown_fidelity` |
| An observable moment (`lem:moment`) | [NamedRates](../lean/IndependentSwitching/NamedRates.lean) | `two_site_moment`, `score_ignores_flip` |
| Residual factor (`lem:residual`) | [NamedRates](../lean/IndependentSwitching/NamedRates.lean) | `residual_factor`, `residual_positive` |
| Recovery in coordinate order (`thm:named`) | [NamedRates](../lean/IndependentSwitching/NamedRates.lean) | `named_rates` |
| Leaf-pair witnesses (`cor:landmarks`) | [Landmarks](../lean/IndependentSwitching/Landmarks.lean) | `landmark_rates` |
| Product moment (`thm:product`) | [Main](../lean/IndependentSwitching/Main.lean) | `product_moment`, `emission_normalized`, `block_mass_normalized` |
| Duality (`thm:dual`) | [Main](../lean/IndependentSwitching/Main.lean) | `dual_score`, `centered_factor_bound`, `product_score_bound`, `conditional_score_bound`, `dual_expectation` |
| Perturbation (`thm:perturb`) | [Main](../lean/IndependentSwitching/Main.lean) | `score_perturbation`, `centered_score_perturbation` |
| Observable error (`thm:l1`) | [Main](../lean/IndependentSwitching/Main.lean) | `observable_l1_error` |
| Threshold with observation error (`thm:threshold`) | [Main](../lean/IndependentSwitching/Main.lean) | `noisy_support_threshold`, `support_threshold` |
| Independent-switch budget (`thm:budget`) | [Main](../lean/IndependentSwitching/Main.lean) | `heterogeneous_switch_budget`, `independent_change_budget`, `independent_initial_mass`, `independent_law_exists`, `independent_change_exact` |
| Uniform heterogeneous RM recovery (`thm:rm`) | [Main](../lean/IndependentSwitching/Main.lean) | `uniform_parent_choices`, `xor_state_zero`, `vertex_switch_budget`, `rm_support_recovery`, `vertex_no_switch`, `rm_exact` |
| Two-step kernel (`thm:square`) | [RateRecovery](../lean/IndependentSwitching/RateRecovery.lean) | `cube_transition_mask`, `cube_transition_square`, `squared_rate_range` |
| Product intervals (`thm:interval`) | [RateRecovery](../lean/IndependentSwitching/RateRecovery.lean) | `cube_interval_le`, `cube_interval_iff` |
| Canonical cube and coordinates (`thm:cube`) | [RateRecovery](../lean/IndependentSwitching/RateRecovery.lean) | `square_edge_iff`, `cube_flip_injective`, `square_coordinate_test` |
| Original rate recovery (`thm:rate`) | [RateRecovery](../lean/IndependentSwitching/RateRecovery.lean) | `edge_rate_recovers` |
| Complete state-permutation characterization (`thm:rigidity`) | [RateRecovery](../lean/IndependentSwitching/RateRecovery.lean) | `switching_cube_iff`, `switching_rates_identifiable` |
| Fair-coordinate factor (`thm:fairfactor`) | [HalfRates](../lean/IndependentSwitching/HalfRates.lean) | `half_kernel_formula` |
| Canonical row quotient (`thm:halfquotient`) | [HalfRates](../lean/IndependentSwitching/HalfRates.lean) | `half_rows_iff`, `half_class_size`, `half_aggregate` |
| All interior rate multisets (`thm:allrates`) | [HalfConjugacy](../lean/IndependentSwitching/HalfConjugacy.lean) | `all_interior_rates_identifiable` |
| An endpoint obstruction (`thm:boundary`) | [RateRecovery](../lean/IndependentSwitching/RateRecovery.lean) | `shear_involutive`, `boundary_kernels_conjugate`, `boundary_rates_not_equivalent` |

## Model and assumptions

[Defs](../lean/IndependentSwitching/Defs.lean) defines the model used in the standalone Challenge. A `Peel` records the ordered leaves and whether the second is a hybrid leaf. The active set and choice rule in `orderedHistory` determine the next eligible pair. `pairKind` is computed by insertions. `resolutionMean` averages over the two parent choices at each hybrid step. `pairSignal` evaluates the generating function that `resolution_signal` proves equal to this resolution average. The terminal filler length does not enter an active pair.

The finite exceptional set in `single_site_history_recovery` may depend on the history length bound, taxa and selection rule. `explicit_history_recovery` needs only a bound R on hybrid steps and a positive fidelity z with 2^R z < 1. For reduced rational fidelity a/b with a+b > 2^R, `rational_history_recovery` applies across the mutation range. The competing histograms in `rational_mass_collision` establish sharpness for arbitrary length laws on the probability grid. The decoder and its cost are outside Lean. The calibration result requires the distribution of conditional pair fidelities over uniform resolutions. The unconditional one-site law alone gives their averages.

The finite path kernel gives conditional pair masses. For `landmark_rates`, the emission table obeys those masses on the selected pairs. The short distance is constant when the chosen bit is zero, the alternative is strictly longer and later bits have no effect. The coefficient in the two-site residual calculation stays positive even at endpoint rates. The manuscript constructs these witnesses on a given tree-child graph.

The directed graph interpretation of ordered histories, selection of witnesses on a graph and rerooting argument are on paper. The cited graph and hidden Markov identification results are external to Lean. [Executable checks](../checks/VERIFICATION.md) independently measure unsuppressed distances and compare mutation and switching laws. The [source notes](REPORT.md) specify which assumptions each application uses.

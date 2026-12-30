# Correspondence between the paper and Lean

The [paper](paper.tex) and [formalization manifest](../lean/palomar/MultiParent/formalization.yaml) use the labels below. The [Challenge](../lean/palomar/MultiParent/Challenge.lean) imports the definitions. The [Solution](../lean/palomar/MultiParent/Solution.lean) applies the indicated theorems. The [target map](../checks/target-map.json) links the exported statements to their proofs.

| Paper result | Proof source | Declarations |
| --- | --- | --- |
| Finite averages (`lem:sums`) | [Distances](../lean/MultiParent/Distances.lean) | `sum_times_constant`, `sum_indicator`, `weighted_constant` |
| Finite averages (`lem:sums`) | [Boundary](../lean/MultiParent/Boundary.lean) | `increase_exists` |
| Scaffold inverse (`thm:scaffold`) | [Scaffold](../lean/MultiParent/Scaffold.lean) | `attachment_row_sum`, `scaffold_pendant_inverse`, `scaffold_child_inverse`, `scaffold_identifiable` |
| Scaffold inverse (`thm:scaffold`) | [Decode](../lean/MultiParent/Decode.lean) | `decode_diagonal`, `decode_anchor`, `decode_pair`, `decode_hybrid`, `decode_data`, `decode_inverse`, `weighted_pendant_eq`, `weighted_pendant_data`, `affine_child_data` |
| Scaffold inverse (`thm:scaffold`) | [Positive](../lean/MultiParent/Positive.lean) | `affine_child_eq` |
| Private observations (`lem:witness`) | [Witness](../lean/MultiParent/Witness.lean) | `witness_pendant`, `witness_observations` |
| Pseudometric image and fibre (`thm:metric`) | [Metric](../lean/MultiParent/Metric.lean) | `twice_bound`, `feasible_of_metric`, `metric_of_feasible`, `metric_fiber`, `metric_image` |
| Segments of laws (`cor:segment`) | [Segment](../lean/MultiParent/Segment.lean) | `sum_mix`, `mix_dot`, `mix_pendant`, `mix_child`, `mix_law`, `mix_bound`, `mix_side_bound`, `feasible_segment`, `mix_injective`, `metric_segment` |
| Recovery of the arm bases (`lem:core`) | [Core](../lean/MultiParent/Core.lean) | `graft_diagonal`, `graft_metric`, `graft_totals`, `decode_graft`, `forked_bound`, `forked_lift`, `forked_unique` |
| Positive fibre on a fixed core (`thm:graft`) | [Positive](../lean/MultiParent/Positive.lean) | `graft_interior`, `interior_graft`, `interior_realization`, `positive_graft_fiber` |
| Linear uniqueness test (`thm:step`) | [Identifiability](../lean/MultiParent/Identifiability.lean) | `positive_step`, `common_step`, `calibration_mix`, `interior_step`, `interior_unique`, `graft_identifiable` |
| Calibrated rows and necessary sampling (`lem:design`) | [Design](../lean/MultiParent/Design.lean) | `design_row`, `design_calibration`, `short_system`, `incomplete_calibration` |
| Calibrated rows and necessary sampling (`lem:design`) | [Tree](../lean/MultiParent/Tree.lean) | `graft_sampling_required` |
| Weighted clades (`lem:clades`) | [Clades](../lean/MultiParent/Clades.lean) | `shared_symm`, `shared_nonneg`, `shared_le`, `shared_nested`, `clade_overlap`, `clade_tree` |
| A positive coordinate with nonnegative row sum (`lem:cherry`) | [Cherry](../lean/MultiParent/Cherry.lean) | `overlap_symm`, `overlap_nonneg`, `overlap_le`, `cherry_exists`, `cherry_agree`, `coalesce_sum`, `coalesce_total`, `coalesce_outside`, `cherry_rows`, `diagonal_shift`, `coalesce_inside`, `no_positive`, `supporting_leaf` |
| Exact tree sampling criterion (`thm:tree`) | [Tree](../lean/MultiParent/Tree.lean) | `design_graft`, `signed_row`, `tree_calibration`, `tree_sampling`, `tree_witness_sampling` |
| Observable summary (`lem:summary`) | [Distances](../lean/MultiParent/Distances.lean) | `weighted_hybrid`, `distance_eq_summary`, `sameDistances_of_summary_eq`, `recover_trunk`, `recover_total`, `recover_mass`, `recover_child`, `recover_markedArm`, `recover_witness`, `summary_eq_of_sameDistances`, `sameDistances_iff_summary_eq` |
| Complete positive parameter fibre (`thm:fibre`) | [Fibres](../lean/MultiParent/Fibres.lean) | `mass_pos`, `total_pos`, `self_in_fiber`, `probabilityFiber_iff`, `reparameterize_valid`, `summary_reassemble`, `reparameterize_summary`, `reparameterize_self`, `fiber_of_summary_eq`, `quotient_of_summary_eq`, `eq_reparameterize_of_summary_eq`, `fiber_realization`, `complete_fiber`, `known_probabilities_identify` |
| Sharp sampling criterion (`thm:sampling`) | [Sampling](../lean/MultiParent/Sampling.lean) | `probabilities_unique_of_sampling`, `identifiable_of_sampling`, `lower_lt_probability`, `sum_shift`, `transfer_in_fiber`, `transfer_distinct`, `transfer_parameters_distinct`, `two_uncalibrated_ambiguity`, `identifiable_iff_sampling` |
| Boundary fibre and sampling (`thm:edge`) | [Boundary](../lean/MultiParent/Boundary.lean) | `boundary_mass_bound`, `boundary_of_summary`, `boundary_realization`, `boundary_fiber`, `slack_gap`, `weak_lower_bound`, `rigid_probabilities`, `boundary_transfer`, `boundary_sampling` |

## Definitions and scope

[Defs](../lean/MultiParent/Defs.lean) defines `attachmentData`, `displayedDistance`, `distance`, the positive star parameters and their summary. [BoundaryDefs](../lean/MultiParent/BoundaryDefs.lean) distinguishes probability freedom from the possibility of decreasing a coordinate.

[MetricDefs](../lean/MultiParent/MetricDefs.lean) defines a pseudometric on the root and parents with nonnegative pendant lengths. `Feasible` contains the linear conditions, and `decode` gives the inverse.

[CoreDefs](../lean/MultiParent/CoreDefs.lean) defines the witness observations, the arm bases and their distances. `Forked` specifies the equality case for a root triangle at every arm base. `Calibration` imposes normalization and the calibrated rows. `Interior` includes all strict length and probability bounds.

[TreeDefs](../lean/MultiParent/TreeDefs.lean) uses the shared-depth condition `TreeCore`. [CladeDefs](../lean/MultiParent/CladeDefs.lean) models a rooted tree by its weighted clades. The conclusion of `tree_witness_sampling` permits every pseudometric competitor, even with zero lengths, when the true arms, private pendants and child length are positive.

The model begins with the attachment equations. Weighted clades supply tree cores. Star distances are defined on every pair of sampled tips and averaged over displayed choices. Reduction of a general network to these equations, numerical examples and the Python solver lie outside the kernel proofs.

# Lean proof map

[Paper](paper.pdf) · [Challenge](../lean/palomar/NetworkFit/Challenge.lean) · [Solution](../lean/palomar/NetworkFit/Solution.lean) · [Verification](../SUBMISSION.md)

The [finite probability definitions](../lean/NetworkFit/Defs.lean) allow arbitrary dependence among rows. The exact infimum uses a nonempty null and nonnegative scores. The [network definitions](../lean/NetworkFit/GridDefs.lean) assign one graph per candidate, a parameter design and a list of alternative rooted topologies at each locus. The [first-event calculation](../lean/WholeGeneML/Coalescent.lean) enters the [circuit rounding proof](../lean/WholeGeneML/Grid.lean) through the network traversal.

The grid proof uses network first-event equations, supplied locus designs, positive row masses and the true marginal law. It establishes simultaneous rounding, a bracket on the full infimum, finite-sample validity and convergence. Sampling consistency, the mapping to unrooted observations, enumeration of the binary topology family and Python execution are separate mathematical or computational checks.

The theorem names below have prefix `NetworkFit` in the library and `NetworkFitChallenge` in both interfaces. Shared results on nonnegativity and rejection use [finite sums](../lean/NetworkFit/Finite.lean). The [route table](paper_routes.tsv) lists references in the numbered proofs.

| Manuscript label | Principal module | Declarations |
| --- | --- | --- |
| `prop:mean` | [Proof](../lean/NetworkFit/Finite.lean) | `evidence_nonneg`, `evidence_mean`, `finite_markov` |
| `thm:profile` | [Proof](../lean/NetworkFit/Profile.lean) | `profile_lower`, `profile_valid`, `certificate_valid`, `profile_antitone`, `fitted_point_upper` |
| `prop:training` | [Proof](../lean/NetworkFit/Finite.lean) | `training_valid` |
| `prop:polya` | [Proof](../lean/NetworkFit/Predictive.lean) | `predictive_positive`, `predictive_normalized`, `polya_positive`, `polya_normalized`, `polya_closed`, `universal_mass`, `iid_count_likelihood`, `iid_projection` |
| `thm:ray` | [Proof](../lean/NetworkFit/TreeRay.lean) | `rayFit_bounds`, `ray_maximum`, `rayEnvelope_positive`, `tree_ray_envelope` |
| `thm:envelope` | [Proof](../lean/NetworkFit/Profile.lean) | `envelope_certificate`, `lower_le_profile` |
| `thm:cycleimage` | [Proof](../lean/NetworkFit/FourCycle.lean) | `cycle_formula`, `cycle_image`, `cycle_fibre` |
| `thm:cycleprofile` | [Proof](../lean/NetworkFit/FourCycle.lean) | `cycle_fit_feasible`, `cycle_fit_maximum`, `cycleEnvelope_positive`, `cycle_supremum` |
| `prop:cycleunion` | [Proof](../lean/NetworkFit/FourCycle.lean) | `cycle_order_union` |
| `prop:size` | [Proof](../lean/NetworkFit/Profile.lean) | `nested_size_valid` |
| `prop:limits` | [Proof](../lean/NetworkFit/Profile.lean) | `product_invalid`, `relaxation_gap`, `saturated_no_power`, `mixture_dominated` |
| `lem:gridrows` | [Proof](../lean/NetworkFit/Shared.lean) | `grid_rows` |
| `thm:grid` | [Proof](../lean/NetworkFit/Shared.lean) | `grid_minimum`, `grid_certificate`, `grid_bracket`, `grid_validity` |
| `thm:converge` | [Proof](../lean/NetworkFit/Shared.lean) | `grid_convergence` |

The closed four-cycle optimum can have a zero cell. The supremum compares it with positive parameters by an interior perturbation. The fixed-data grid theorem instead retains a common fraction of every word probability under one simultaneous rounding. Neither argument licenses optional stopping on the data.

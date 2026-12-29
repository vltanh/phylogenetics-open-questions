# Correspondence between the paper and Lean

The [paper](paper.tex) and the [formalization manifest](../lean/palomar/QuartetErrors/formalization.yaml) identify results by theorem label. The [Challenge](../lean/palomar/QuartetErrors/Challenge.lean) imports definitions and the [Solution](../lean/palomar/QuartetErrors/Solution.lean) applies the declarations below. The [reference check](../checks/check_routes.py) uses the direct dependencies of these proofs.

| Paper result | Proof source | Declaration |
| --- | --- | --- |
| `lem:survive` | [Channel](../lean/QuartetErrors/Channel.lean) | `reachable_iff` |
| `thm:interval` | [Interval](../lean/QuartetErrors/Interval.lean) | `interval_feasible_iff` |
| `cor:fixed` | [Interval](../lean/QuartetErrors/Interval.lean) | `tree_feasible_iff` |
| `cor:fixed` | [Interval](../lean/QuartetErrors/Interval.lean) | `cut_feasible_iff` |
| `thm:margins` | [Interval](../lean/QuartetErrors/Interval.lean) | `any_tree_feasible_iff` |
| `thm:margins` | [Interval](../lean/QuartetErrors/Interval.lean) | `any_cut_feasible_iff` |
| `thm:margins` | [Margins](../lean/QuartetErrors/Margins.lean) | `tree_margin_sorted` |
| `thm:margins` | [Margins](../lean/QuartetErrors/Margins.lean) | `cut_margin_sorted` |
| `thm:box` | [Margins](../lean/QuartetErrors/Margins.lean) | `tree_box_lower` |
| `thm:box` | [Margins](../lean/QuartetErrors/Margins.lean) | `tree_box_attainment` |
| `thm:box` | [Margins](../lean/QuartetErrors/Margins.lean) | `cut_box_lower` |
| `thm:box` | [Margins](../lean/QuartetErrors/Margins.lean) | `cut_box_attainment` |
| `prop:positive` | [Margins](../lean/QuartetErrors/Margins.lean) | `positive_survives` |
| `prop:positive` | [Margins](../lean/QuartetErrors/Margins.lean) | `positive_tree_attainer` |
| `thm:cycle` | [FourCycle](../lean/QuartetErrors/FourCycle.lean) | `four_cycle_inverse` |
| `cor:ambiguity` | [FourCycle](../lean/QuartetErrors/FourCycle.lean) | `tree_cycle_ambiguity` |
| `thm:preservers` | [Preservers](../lean/QuartetErrors/Preservers.lean) | `cut_preserver_iff` |
| `thm:preservers` | [Preservers](../lean/QuartetErrors/Preservers.lean) | `tree_preserver_iff` |
| `thm:probes` | [Preservers](../lean/QuartetErrors/Preservers.lean) | `cut_preserver_probes_iff` |
| `thm:probes` | [Preservers](../lean/QuartetErrors/Preservers.lean) | `tree_preserver_probes_iff` |
| `cor:symmetric` | [Preservers](../lean/QuartetErrors/Preservers.lean) | `tree_preserver_small_error_iff` |
| `cor:symmetric` | [Preservers](../lean/QuartetErrors/Preservers.lean) | `cut_preserver_small_error_iff` |
| `prop:cutoffs` | [Preservers](../lean/QuartetErrors/Preservers.lean) | `tree_preserver_cutoff_sharp` |
| `prop:cutoffs` | [Preservers](../lean/QuartetErrors/Preservers.lean) | `cut_preserver_cutoff_sharp` |
| `thm:panels` | [Replicate](../lean/QuartetErrors/Replicate.lean) | `directional_calibration` |
| `thm:panels` | [Replicate](../lean/QuartetErrors/Replicate.lean) | `calibrated_caps` |
| `thm:panels` | [Replicate](../lean/QuartetErrors/Replicate.lean) | `total_calibration` |
| `thm:panels` | [Replicate](../lean/QuartetErrors/Replicate.lean) | `max_disagreement` |
| `thm:screen` | [Replicate](../lean/QuartetErrors/Replicate.lean) | `box_intersection` |
| `thm:screen` | [Replicate](../lean/QuartetErrors/Replicate.lean) | `calibrated_screen` |
| `thm:screen` | [Replicate](../lean/QuartetErrors/Replicate.lean) | `calibrated_star` |
| `thm:bound` | [Family](../lean/QuartetErrors/Family.lean) | `simultaneous_bound` |
| `thm:bound` | [Replicate](../lean/QuartetErrors/Replicate.lean) | `rational_radius` |
| `prop:alias` | [Replicate](../lean/QuartetErrors/Replicate.lean) | `indistinguishable_panels` |

Lean proves the channel thresholds and preserver classification, finite-mixture error bounds, strict-mode counterexample, spoke and star screens, simultaneous probability bound and integer-radius criterion. The paper specifies sampling designs, converts pair counts to bounded variables, and interprets the CF formulas. The stochastic graph derivation, verification of a particular sequence estimator and execution of the rational programs are outside the Lean statements.

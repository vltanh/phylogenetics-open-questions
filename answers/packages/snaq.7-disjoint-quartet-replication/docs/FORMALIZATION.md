# Correspondence between the paper and Lean

The [paper](paper.tex) and the [formalization manifest](../lean/palomar/QuartetReplication/formalization.yaml) identify results by theorem label. The [Challenge](../lean/palomar/QuartetReplication/Challenge.lean) imports definitions and the [Solution](../lean/palomar/QuartetReplication/Solution.lean) applies the declarations below. The [reference check](../checks/check_routes.py) uses the direct dependencies of these proofs.

| Paper result | Proof source | Declaration |
| --- | --- | --- |
| `thm:envelope` | [Moments](../lean/QuartetReplication/Moments.lean) | `energy_nonneg` |
| `thm:envelope` | [Moments](../lean/QuartetReplication/Moments.lean) | `weighted_square_le` |
| `thm:envelope` | [Moments](../lean/QuartetReplication/Moments.lean) | `weighted_gap_identity` |
| `thm:envelope` | [Moments](../lean/QuartetReplication/Moments.lean) | `weighted_square_lt` |
| `thm:envelope` | [Moments](../lean/QuartetReplication/Moments.lean) | `weighted_energy_le` |
| `thm:envelope` | [Moments](../lean/QuartetReplication/Moments.lean) | `weighted_energy_lt` |
| `thm:envelope` | [Moments](../lean/QuartetReplication/Moments.lean) | `weighted_mean` |
| `thm:mixture` | [Moments](../lean/QuartetReplication/Moments.lean) | `mixture_energy` |
| `thm:mixture` | [Moments](../lean/QuartetReplication/Moments.lean) | `mixture_lower` |
| `thm:mixture` | [Moments](../lean/QuartetReplication/Moments.lean) | `uniform_near_maximum` |
| `thm:mixture` | [Moments](../lean/QuartetReplication/Moments.lean) | `equal_weight_ratio` |
| `thm:mixture` | [Moments](../lean/QuartetReplication/Moments.lean) | `inflation_bounds` |
| `thm:mixture` | [Calibration](../lean/QuartetReplication/Calibration.lean) | `mixture_mass_nonneg` |
| `thm:mixture` | [Calibration](../lean/QuartetReplication/Calibration.lean) | `mixture_mass_one` |
| `thm:mixture` | [Calibration](../lean/QuartetReplication/Calibration.lean) | `mixture_coordinate_energy` |
| `thm:mixture` | [Calibration](../lean/QuartetReplication/Calibration.lean) | `mixture_coordinate_mean` |
| `thm:mixture` | [Calibration](../lean/QuartetReplication/Calibration.lean) | `effective_replication_bound` |
| `lem:mgf` | [Stems](../lean/QuartetReplication/Stems.lean) | `kingmanMGF_closed` |
| `lem:mgf` | [Stems](../lean/QuartetReplication/Stems.lean) | `kingmanMGF_lt_three` |
| `lem:mgf` | [Stems](../lean/QuartetReplication/Stems.lean) | `kingmanMGF_nonneg` |
| `lem:mgf` | [Stems](../lean/QuartetReplication/Stems.lean) | `conditional_survival_bound` |
| `lem:mgf` | [Stems](../lean/QuartetReplication/Stems.lean) | `finite_stem_tail` |
| `thm:stems` | [Stems](../lean/QuartetReplication/Stems.lean) | `four_stems` |
| `thm:stems` | [Stems](../lean/QuartetReplication/Stems.lean) | `explicit_stem_length` |
| `thm:stems` | [Calibration](../lean/QuartetReplication/Calibration.lean) | `product_success_lower` |
| `thm:stems` | [Calibration](../lean/QuartetReplication/Calibration.lean) | `stemSuccess_bounds` |
| `thm:stems` | [Calibration](../lean/QuartetReplication/Calibration.lean) | `four_stem_weighted_bounds` |
| `lem:taxa` | [Stems](../lean/QuartetReplication/Stems.lean) | `quartet_card` |
| `lem:taxa` | [Stems](../lean/QuartetReplication/Stems.lean) | `quartet_disjoint` |
| `lem:taxa` | [Stems](../lean/QuartetReplication/Stems.lean) | `prune_graft` |
| `prop:calibration` | [Calibration](../lean/QuartetReplication/Calibration.lean) | `test_mixture_error` |
| `prop:calibration` | [Calibration](../lean/QuartetReplication/Calibration.lean) | `simultaneous_coupling` |
| `prop:calibration` | [Calibration](../lean/QuartetReplication/Calibration.lean) | `replicated_log_score` |
| `prop:calibration` | [Calibration](../lean/QuartetReplication/Calibration.lean) | `replicated_contrast` |
| `lem:step` | [EValues](../lean/QuartetReplication/EValues.lean) | `marginal_ratio` |
| `lem:step` | [EValues](../lean/QuartetReplication/EValues.lean) | `exponential_step` |
| `lem:step` | [EValues](../lean/QuartetReplication/EValues.lean) | `score_difference` |
| `thm:stop` | [EValues](../lean/QuartetReplication/EValues.lean) | `crossing_budget` |
| `thm:stop` | [Selection](../lean/QuartetReplication/Selection.lean) | `anytime_contrast` |
| `thm:selector` | [Selection](../lean/QuartetReplication/Selection.lean) | `selection_le` |
| `thm:selector` | [Selection](../lean/QuartetReplication/Selection.lean) | `selection_lower` |
| `thm:selector` | [Selection](../lean/QuartetReplication/Selection.lean) | `anytime_selection` |
| `lem:distance` | [Distance](../lean/QuartetReplication/Distance.lean) | `cell_distance` |
| `lem:distance` | [Distance](../lean/QuartetReplication/Distance.lean) | `report_distance` |
| `lem:distance` | [Distance](../lean/QuartetReplication/Distance.lean) | `empirical_gap` |
| `lem:distance` | [Counts](../lean/QuartetReplication/Counts.lean) | `fit_grouped` |
| `lem:distance` | [Counts](../lean/QuartetReplication/Counts.lean) | `fit_frequencies` |
| `lem:distance` | [Power](../lean/QuartetReplication/Power.lean) | `exclusion` |
| `lem:distance` | [Power](../lean/QuartetReplication/Power.lean) | `reject_ranks` |
| `lem:regret` | [Envelope](../lean/QuartetReplication/Envelope.lean) | `log_type_bound` |
| `lem:regret` | [Envelope](../lean/QuartetReplication/Envelope.lean) | `count_identity` |
| `lem:regret` | [Envelope](../lean/QuartetReplication/Envelope.lean) | `hits_sum` |
| `lem:regret` | [Envelope](../lean/QuartetReplication/Envelope.lean) | `addOne_distribution` |
| `lem:regret` | [Envelope](../lean/QuartetReplication/Envelope.lean) | `update_product` |
| `lem:regret` | [Envelope](../lean/QuartetReplication/Envelope.lean) | `row_factorial` |
| `lem:regret` | [Regret](../lean/QuartetReplication/Regret.lean) | `regret_cell` |
| `lem:regret` | [Regret](../lean/QuartetReplication/Regret.lean) | `prediction_grouped` |
| `lem:regret` | [Regret](../lean/QuartetReplication/Regret.lean) | `predictor_regret` |
| `thm:rank` | [Regret](../lean/QuartetReplication/Regret.lean) | `rank_control` |
| `thm:rank` | [Regret](../lean/QuartetReplication/Regret.lean) | `rank_power` |

Lean proves the finite weighted-score and stem bounds, conditional likelihood comparison, crossing recursion, selection, multinomial regret bound and exclusion inequality. The paper gives the MSC interpretation, limiting arguments, concentration estimate and continuous-class comparison.

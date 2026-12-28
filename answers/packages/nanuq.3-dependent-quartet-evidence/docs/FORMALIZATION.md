# Correspondence between the paper and Lean

The [paper](paper.tex) and the [formalization manifest](../lean/palomar/QuartetEvidence/formalization.yaml) identify results by theorem label. The [Challenge](../lean/palomar/QuartetEvidence/Challenge.lean) imports definitions and the [Solution](../lean/palomar/QuartetEvidence/Solution.lean) applies the declarations below. The [reference check](../checks/check_routes.py) uses the direct dependencies of these proofs.

| Paper result | Proof source | Declaration |
| --- | --- | --- |
| `prop:factor` | [Main](../lean/QuartetEvidence/Main.lean) | `multiplier_average` |
| `prop:factor` | [Main](../lean/QuartetEvidence/Main.lean) | `multiplier_nonneg` |
| `prop:factor` | [Main](../lean/QuartetEvidence/Main.lean) | `beta_bet_bounds` |
| `prop:factor` | [Main](../lean/QuartetEvidence/Main.lean) | `beta_predictive_factors` |
| `prop:factor` | [Main](../lean/QuartetEvidence/Main.lean) | `pair_capital_zero` |
| `prop:factor` | [Main](../lean/QuartetEvidence/Main.lean) | `pair_capital_left` |
| `prop:factor` | [Main](../lean/QuartetEvidence/Main.lean) | `pair_capital_right` |
| `prop:factor` | [Main](../lean/QuartetEvidence/Main.lean) | `beta_strategy_bounds` |
| `prop:factor` | [Main](../lean/QuartetEvidence/Main.lean) | `beta_wealth_counts` |
| `lem:stop` | [Main](../lean/QuartetEvidence/Main.lean) | `stopped_capital_le` |
| `thm:evalue` | [Main](../lean/QuartetEvidence/Main.lean) | `axis_step` |
| `thm:evalue` | [Main](../lean/QuartetEvidence/Main.lean) | `cut_nonneg` |
| `thm:evalue` | [Main](../lean/QuartetEvidence/Main.lean) | `stopped_cut_evalue` |
| `lem:hit` | [Main](../lean/QuartetEvidence/Main.lean) | `hit_capital_bound` |
| `thm:fwer` | [Main](../lean/QuartetEvidence/Main.lean) | `cut_crossing_bound` |
| `thm:fwer` | [Main](../lean/QuartetEvidence/Main.lean) | `familywise_crossing_bound` |
| `prop:sc` | [Main](../lean/QuartetEvidence/Main.lean) | `fdp_bound` |
| `prop:sc` | [Main](../lean/QuartetEvidence/Main.lean) | `threshold_selfconsistent` |
| `thm:fdr` | [Main](../lean/QuartetEvidence/Main.lean) | `stopped_fdr` |
| `thm:fdr` | [Main](../lean/QuartetEvidence/Main.lean) | `stopped_fdr_level` |
| `prop:one` | [Main](../lean/QuartetEvidence/Main.lean) | `universal_one_locus_iff` |
| `prop:bias` | [Main](../lean/QuartetEvidence/Main.lean) | `current_locus_selection_bias` |
| `thm:signs` | [Signs](../lean/QuartetEvidence/Signs.lean) | `sign_coverage` |
| `thm:signs` | [Signs](../lean/QuartetEvidence/Signs.lean) | `sign_exact` |
| `thm:directions` | [Signs](../lean/QuartetEvidence/Signs.lean) | `directed_step` |
| `thm:directions` | [Signs](../lean/QuartetEvidence/Signs.lean) | `sign_family` |
| `thm:power` | [Power](../lean/QuartetEvidence/Power.lean) | `inverse_factor` |
| `thm:power` | [Power](../lean/QuartetEvidence/Power.lean) | `inverse_mean` |
| `thm:power` | [Power](../lean/QuartetEvidence/Power.lean) | `inverse_decay` |
| `thm:power` | [Power](../lean/QuartetEvidence/Power.lean) | `directed_power` |

Lean proves conditional capital inequalities, finite stopping and crossing bounds, star and tree-ray classification from strict comparisons, finite power by reciprocal wealth, exact cut counts and false discovery control. The unlimited horizon limit, scale schedule, sorting implementation, numerical examples and interpretation of gene-tree pruning are given in the paper.

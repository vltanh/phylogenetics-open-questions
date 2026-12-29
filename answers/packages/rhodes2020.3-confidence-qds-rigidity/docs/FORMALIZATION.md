# Correspondence between the paper and Lean

The [manuscript](paper.tex) and [formalization manifest](../lean/palomar/ConfidenceQDS/formalization.yaml) use the same labels. Each row maps a numbered argument to its source declarations. The [target map](../checks/target-map.json) connects them to the `ConfidenceQDSChallenge` statements in [Challenge](../lean/palomar/ConfidenceQDS/Challenge.lean) and [Solution](../lean/palomar/ConfidenceQDS/Solution.lean). The declaration audit checks the proofs and their dependencies.

| Paper argument | Source | Declarations |
| --- | --- | --- |
| Placements (`lem:placements`) | [Placements](../lean/ConfidenceQDS/Placements.lean) | `five_leaf_coverage`, `five_leaf_realization`, `target_after_deletion`, `partner_after_deletion`, `partner_distinct` |
| Placements (`lem:placements`) | [Attachment](../lean/ConfidenceQDS/Attachment.lean) | `neighborhood_from_cherries` |
| Scoring (`lem:score`) | [Scoring](../lean/ConfidenceQDS/Scoring.lean) | `loss_by_slot`, `score_le_loss`, `score_attained`, `minimum_exists` |
| Cost of a disagreement (`lem:group`) | [Placements](../lean/ConfidenceQDS/Placements.lean) | `placement_difference`, `single_difference` |
| Cost of a disagreement (`lem:group`) | [Scoring](../lean/ConfidenceQDS/Scoring.lean) | `floor_attained`, `group_nonneg`, `group_difference` |
| Local identifiability (`thm:threshold`) | [Threshold](../lean/ConfidenceQDS/Threshold.lean) | `budget_implies_unique`, `split_witness`, `exact_budget_criterion` |
| Half of the group mass (`cor:half`) | [Threshold](../lean/ConfidenceQDS/Threshold.lean) | `half_mass`, `unit_mass` |
| Recovery of the QDS matrix (`thm:recovery`) | [Recovery](../lean/ConfidenceQDS/Recovery.lean) | `decode_budget`, `restrict_loss`, `matrix_recovery`, `unweighted_recovery` |
| Recovery of the QDS matrix (`thm:recovery`) | [Attachment](../lean/ConfidenceQDS/Attachment.lean) | `tree_recovery` |
| Certificate of weighted agreement (`thm:cert`) | [Recovery](../lean/ConfidenceQDS/Recovery.lean) | `certificate` |
| Certificate of weighted agreement (`thm:cert`) | [Attachment](../lean/ConfidenceQDS/Attachment.lean) | `strict_certificate` |
| Sharp unit-weight bound (`thm:sharp`) | [Sharp](../lean/ConfidenceQDS/Sharp.lean) | `reversed_injective`, `ordered_pairings`, `reversed_difference`, `end_count`, `midpoint_table` |
| Switch identity (`lem:switch`) | [Gadget](../lean/ConfidenceQDS/Gadget.lean) | `rankOne_injective`, `rankTwo_injective`, `rankOne_first`, `rankTwo_first`, `local_defect_identity`, `local_exchange`, `local_witness` |
| Universal rigidity (`thm:rigidity`) | [Rigidity](../lean/ConfidenceQDS/Rigidity.lean) | `exchange_connects`, `exchange_from_five`, `universal_rigidity`, `uniform_iff_switches`, `nonuniform_has_caterpillar_witness` |
| Pendant adjustments (`cor:pendant`) | [Rigidity](../lean/ConfidenceQDS/Rigidity.lean) | `pendant_corrections_cancel` |
| First merge (`thm:nj`) | [NeighborJoining](../lean/ConfidenceQDS/NeighborJoining.lean) | `nj_table`, `nj_minimum_below`, `nj_minimum_tie`, `nj_minimum_above`, `wrong_pairs_are_noncherries` |
| Normalized weights (`cor:normalized`) | [NeighborJoining](../lean/ConfidenceQDS/NeighborJoining.lean) | `example_weights_positive`, `normalized_weights_valid`, `normalized_criterion_formula`, `normalized_minimum_iff`, `normalized_wrong_first_merge` |

## Formal models

[Defs](../lean/ConfidenceQDS/Defs.lean) defines the target matching, the cherry relation and the quartet observations after deletion. The five-leaf lemmas use pairs of disjoint cherries. `displaysPartner` tests for a surviving cherry, and `partner_after_deletion` proves the formula used by the decoder. A `Slot` is the direct report or the pair of an external leaf and a deleted leaf. A `Placement` is the central edge or a pendant edge.

The abstract table in `matrix_recovery` ranges over a finite type A, with each target assigning an injective index to its neighborhood and a relabeling to each slot. In the application, A indexes the four-subsets in their fixed order. Relabeling preserves the direct resolution or records the external leaf's mate. The local copies of E may be indexed by the ordered list of leaves outside each target. These choices give injective indices and the cherry data for `tree_recovery`. The quartet matrix counts separated pairs, doubles the count and adds the QDS off-diagonal constant.

`Separable` means that every partition of the direct and external groups has a part of mass above budget. This is the strict inequality with the minimum over partitions. `exact_budget_criterion` proves local uniqueness for every observation precisely under this condition. `split_witness` gives ambiguity for legal calls when it fails. `certificate` compares the full loss of a candidate with every different table whose neighborhoods admit placements. `strict_certificate` supplies the local gaps under the recovery hypothesis.

The unit-weight witness uses increasing four-tuples. `midpoint_table` computes the losses against the original and reversed terminal orders. The rigidity model codes a caterpillar by distinct natural ranks. The ordered completion sum includes both orders and omits the common off-diagonal constant that cancels from a defect. The six-taxon example restores the constant before evaluating neighbor joining. `pairAt` lists unordered pairs lexicographically.

[Model provenance](REPORT.md) specifies the graph and published inputs. The [independent tests](../checks/VERIFICATION.md) use unrooted binary trees.

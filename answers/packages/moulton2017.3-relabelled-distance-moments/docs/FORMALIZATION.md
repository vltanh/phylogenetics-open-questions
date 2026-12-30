# Correspondence between the paper and Lean

The [paper](paper.tex) and the [formalization manifest](../lean/palomar/NetworkMoments/formalization.yaml) identify results by theorem label. The [Challenge](../lean/palomar/NetworkMoments/Challenge.lean) imports definitions and the [Solution](../lean/palomar/NetworkMoments/Solution.lean) applies the declarations below. The [reference check](../checks/check_routes.py) uses the direct dependencies of these proofs.

| Paper result | Proof source | Declaration |
| --- | --- | --- |
| `lem:fibres` | [Fibres](../lean/NetworkMoments/Fibres.lean) | `colour_preserving_card` |
| `lem:fibres` | [Fibres](../lean/NetworkMoments/Fibres.lean) | `average_colour_match` |
| `lem:threshold` | [Threshold](../lean/NetworkMoments/Threshold.lean) | `card_features` |
| `lem:threshold` | [Threshold](../lean/NetworkMoments/Threshold.lean) | `overlap_features` |
| `lem:threshold` | [Threshold](../lean/NetworkMoments/Threshold.lean) | `distance_is_multiset_RF` |
| `lem:dot` | [Histograms](../lean/NetworkMoments/Histograms.lean) | `histogram_contraction` |
| `lem:hist` | [Histograms](../lean/NetworkMoments/Histograms.lean) | `firstMoment_histogram` |
| `lem:hist` | [Histograms](../lean/NetworkMoments/Histograms.lean) | `secondMoment_histogram` |
| `lem:hist` | [Histograms](../lean/NetworkMoments/Histograms.lean) | `pair_histogram_support_bound` |
| `thm:main` | [Main](../lean/NetworkMoments/Main.lean) | `multiset_RF_mean` |
| `thm:main` | [Main](../lean/NetworkMoments/Main.lean) | `multiset_RF_variance` |
| `lem:graph` | [Graph](../lean/NetworkMoments/Graph.lean) | `graphCluster_relabel` |
| `lem:graph` | [Graph](../lean/NetworkMoments/Graph.lean) | `graphMultiplicity_relabel` |
| `thm:tally` | [Rows](../lean/NetworkMoments/Rows.lean) | `average_tally` |
| `lem:joint` | [Rows](../lean/NetworkMoments/Rows.lean) | `joint_tally` |
| `thm:second` | [Rows](../lean/NetworkMoments/Rows.lean) | `variance_tally` |
| `lem:marks` | [Local](../lean/NetworkMoments/Local.lean) | `marks_match` |
| `lem:local` | [Local](../lean/NetworkMoments/Local.lean) | `local_affine` |
| `thm:local` | [Local](../lean/NetworkMoments/Local.lean) | `local_mean` |
| `thm:local` | [Local](../lean/NetworkMoments/Local.lean) | `local_variance` |
| `lem:tags` | [Tags](../lean/NetworkMoments/Tags.lean) | `tag_difference` |
| `thm:trinet` | [Tags](../lean/NetworkMoments/Tags.lean) | `trinet_identity` |
| `lem:free` | [Factor](../lean/NetworkMoments/Factor.lean) | `free_weight` |
| `lem:factor` | [Factor](../lean/NetworkMoments/Factor.lean) | `marks_weight` |
| `lem:factor` | [Factor](../lean/NetworkMoments/Factor.lean) | `paired_weight` |
| `lem:extend` | [Pattern](../lean/NetworkMoments/Pattern.lean) | `extend_pattern` |
| `thm:mask` | [Pattern](../lean/NetworkMoments/Pattern.lean) | `mask_iff` |
| `lem:marginal` | [Masks](../lean/NetworkMoments/Masks.lean) | `marginal_dot` |
| `thm:invert` | [Masks](../lean/NetworkMoments/Masks.lean) | `exact_coincidences` |
| `lem:shift` | [Mixture](../lean/NetworkMoments/Mixture.lean) | `average_shift` |
| `thm:shape` | [Mixture](../lean/NetworkMoments/Mixture.lean) | `shape_moments` |

Lean verifies the permutation counts, multiset identity, reachability under relabelling, row and pair histograms, marked restrictions, tagged symmetric difference, coincidence inversion and finite mixtures. The paper supplies the graph interpretation of restriction codes, the root decomposition for uniform sampling and the operation bounds.

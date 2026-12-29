# Correspondence between the paper and Lean

The [paper](paper.tex) and the [formalization manifest](../lean/palomar/DenseEnumeration/formalization.yaml) identify results by theorem label. The [Challenge](../lean/palomar/DenseEnumeration/Challenge.lean) imports definitions and the [Solution](../lean/palomar/DenseEnumeration/Solution.lean) applies the declarations below. The [reference check](../checks/check_routes.py) uses the direct dependencies of these proofs.

| Paper result | Proof source | Declaration |
| --- | --- | --- |
| `sn` | [Results](../lean/DenseEnumeration/Results.lean) | `laminar` |
| `sn` | [Results](../lean/DenseEnumeration/Results.lean) | `sn_count` |
| `sn` | [Results](../lean/DenseEnumeration/Results.lean) | `sn_count_total` |
| `sn` | [Results](../lean/DenseEnumeration/Results.lean) | `generating_pair` |
| `home` | [Results](../lean/DenseEnumeration/Results.lean) | `home_choice_bound` |
| `home` | [Clusters](../lean/DenseEnumeration/Clusters.lean) | `homes_for_profile` |
| `home` | [Clusters](../lean/DenseEnumeration/Clusters.lean) | `home_localization` |
| `side` | [Clusters](../lean/DenseEnumeration/Clusters.lean) | `side_for_profile` |
| `side` | [Clusters](../lean/DenseEnumeration/Clusters.lean) | `side_localization` |
| `side` | [Results](../lean/DenseEnumeration/Results.lean) | `side_candidates` |
| `rank` | [Rank](../lean/DenseEnumeration/Rank.lean) | `rank_bijection` |
| `rank` | [Rank](../lean/DenseEnumeration/Rank.lean) | `cost_bijection` |
| `rank` | [Rank](../lean/DenseEnumeration/Rank.lean) | `mixed_radix` |
| `rank` | [Rank](../lean/DenseEnumeration/Rank.lean) | `reachable_cost` |
| `rank` | [Rank](../lean/DenseEnumeration/Rank.lean) | `ranked_models` |
| `rank` | [Cost](../lean/DenseEnumeration/Cost.lean) | `iso_hybrid_count` |
| `rank` | [Cost](../lean/DenseEnumeration/Cost.lean) | `ranked_by_cost` |

Lean proves pair generation, SN-set bounds, home and descendant localization directly on networks, and indexing of disjoint choices and products by total reticulation count. The representative theorem takes a bijective assembly of decorated networks up to isomorphism as a hypothesis. The paper supplies that bijection, interprets the side suffixes, and proves polynomial delay. The Boolean circuit size specification in Specification.lean has no formal proof.

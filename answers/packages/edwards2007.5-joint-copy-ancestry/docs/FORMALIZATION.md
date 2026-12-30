# Correspondence between the paper and Lean

The [paper](paper.tex) and the [formalization manifest](../lean/palomar/JointAncestry/formalization.yaml) identify results by theorem label. The [Challenge](../lean/palomar/JointAncestry/Challenge.lean) imports definitions and the [Solution](../lean/palomar/JointAncestry/Solution.lean) applies the declarations below. The [reference check](../checks/check_routes.py) uses the direct dependencies of these proofs.

| Paper result | Proof source | Declaration |
| --- | --- | --- |
| `lem:prob` | [Laws](../lean/JointAncestry/Laws.lean) | `avg_bind` |
| `lem:prob` | [Laws](../lean/JointAncestry/Laws.lean) | `avg_push` |
| `lem:prob` | [Laws](../lean/JointAncestry/Laws.lean) | `observed_law` |
| `thm:linked` | [Panel](../lean/JointAncestry/Panel.lean) | `extract_linked` |
| `thm:linked` | [Panel](../lean/JointAncestry/Panel.lean) | `marker_law` |
| `lem:events` | [Panel](../lean/JointAncestry/Panel.lean) | `untouched_parent` |
| `lem:events` | [Panel](../lean/JointAncestry/Panel.lean) | `preserve_marker` |
| `lem:events` | [Panel](../lean/JointAncestry/Panel.lean) | `event_coverage` |
| `lem:events` | [Inheritance](../lean/JointAncestry/Inheritance.lean) | `shared_schedule` |
| `thm:moments` | [Moments](../lean/JointAncestry/Moments.lean) | `transmit_spin` |
| `thm:moments` | [Moments](../lean/JointAncestry/Moments.lean) | `pair_step` |
| `thm:moments` | [Moments](../lean/JointAncestry/Moments.lean) | `pair_recursion` |
| `thm:moments` | [Moments](../lean/JointAncestry/Moments.lean) | `moments_bounded` |
| `thm:likelihood` | [Sample](../lean/JointAncestry/Sample.lean) | `posterior_law` |
| `thm:likelihood` | [Comparison](../lean/JointAncestry/Comparison.lean) | `affinity_strict` |
| `thm:likelihood` | [Comparison](../lean/JointAncestry/Comparison.lean) | `affinity_product` |
| `thm:likelihood` | [Comparison](../lean/JointAncestry/Comparison.lean) | `comparison` |
| `lem:reference` | [Reference](../lean/JointAncestry/Reference.lean) | `surviving` |
| `lem:reference` | [Reference](../lean/JointAncestry/Reference.lean) | `waiting_moment` |
| `lem:reference` | [Reference](../lean/JointAncestry/Reference.lean) | `reference_bounds` |
| `lem:reference` | [Reference](../lean/JointAncestry/Reference.lean) | `reference_gap` |
| `thm:perturb` | [Perturb](../lean/JointAncestry/Perturb.lean) | `pair_minorization` |
| `thm:perturb` | [Perturb](../lean/JointAncestry/Perturb.lean) | `perturbation` |
| `thm:perturb` | [Perturb](../lean/JointAncestry/Perturb.lean) | `pair_advantage` |
| `lem:sample` | [Sample](../lean/JointAncestry/Sample.lean) | `likelihood_factorization` |
| `lem:sample` | [Sample](../lean/JointAncestry/Sample.lean) | `exponential_bound` |
| `lem:sample` | [Sample](../lean/JointAncestry/Sample.lean) | `tail` |
| `lem:sample` | [Sample](../lean/JointAncestry/Sample.lean) | `risk_union` |
| `lem:sample` | [Sample](../lean/JointAncestry/Sample.lean) | `contrast_mean` |
| `lem:sample` | [Sample](../lean/JointAncestry/Sample.lean) | `contrast_bound` |
| `thm:recover` | [Recovery](../lean/JointAncestry/Recovery.lean) | `recovery` |
| `thm:recover` | [Clusters](../lean/JointAncestry/Clusters.lean) | `decode_exact` |
| `thm:recover` | [Clusters](../lean/JointAncestry/Clusters.lean) | `cluster_risk` |

Lean verifies finite likelihood operations, linked-site projection, explicit copy events, transfer of a vertical meeting schedule, the moment recursion, pairwise perturbation, concentration, cluster decoding and the likelihood comparison. Population assignment to a tree, interpretation of the meeting schedule, assembly of the tree from its clusters and arithmetic costs are in the paper. Executable examples use exact rational arithmetic.

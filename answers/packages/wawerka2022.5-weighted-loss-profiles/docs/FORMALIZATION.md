# Correspondence between the paper and Lean

The [paper](paper.tex) and the [formalization manifest](../lean/palomar/WeightedLoss/formalization.yaml) identify results by theorem label. The [Challenge](../lean/palomar/WeightedLoss/Challenge.lean) imports definitions and the [Solution](../lean/palomar/WeightedLoss/Solution.lean) applies the declarations below. The [reference check](../checks/check_routes.py) uses the direct dependencies of these proofs.

| Paper result | Proof source | Declaration |
| --- | --- | --- |
| `lem:event` | [Profiles](../lean/WeightedLoss/Profiles.lean) | `event_sum_loss_identity` |
| `lem:root` | [Certificates](../lean/WeightedLoss/Certificates.lean) | `At.root_kept` |
| `thm:regular` | [Certificates](../lean/WeightedLoss/Certificates.lean) | `regular_at` |
| `thm:regular` | [Certificates](../lean/WeightedLoss/Certificates.lean) | `regular_down` |
| `thm:regular` | [Certificates](../lean/WeightedLoss/Certificates.lean) | `regular_weighted_at` |
| `thm:lift` | [Lifting](../lean/WeightedLoss/Lifting.lean) | `switching_lower_bound` |
| `thm:lift` | [Lifting](../lean/WeightedLoss/Lifting.lean) | `weighted_lower_bound` |
| `prop:recurrence` | [Profiles](../lean/WeightedLoss/Profiles.lean) | `at_branch_scores` |
| `prop:recurrence` | [Profiles](../lean/WeightedLoss/Profiles.lean) | `down_branch_scores` |
| `prop:recurrence` | [Profiles](../lean/WeightedLoss/Profiles.lean) | `down_unary_scores` |
| `thm:profiles` | [Profiles](../lean/WeightedLoss/Profiles.lean) | `profile_covers` |
| `thm:profiles` | [Profiles](../lean/WeightedLoss/Profiles.lean) | `profile_convolution` |
| `thm:profiles` | [Profiles](../lean/WeightedLoss/Profiles.lean) | `profile_union` |
| `thm:profiles` | [Profiles](../lean/WeightedLoss/Profiles.lean) | `weighted_profile_representative` |
| `thm:profiles` | [Profiles](../lean/WeightedLoss/Profiles.lean) | `finite_profile_card` |
| `thm:work` | [Profiles](../lean/WeightedLoss/Profiles.lean) | `convolution_work_identity` |
| `thm:work` | [Profiles](../lean/WeightedLoss/Profiles.lean) | `profile_scan_work` |
| `thm:work` | [Profiles](../lean/WeightedLoss/Profiles.lean) | `branching_call_count` |
| `lem:event` | [Profiles](../lean/WeightedLoss/Profiles.lean) | `event_weighted_identity` |
| `thm:assign` | [Assignment](../lean/WeightedLoss/Assignment.lean) | `assign_prune` |
| `thm:assign` | [Assignment](../lean/WeightedLoss/Assignment.lean) | `assign_vars` |
| `thm:assign` | [Assignment](../lean/WeightedLoss/Assignment.lean) | `displayed_split` |
| `thm:survive` | [Survival](../lean/WeightedLoss/Survival.lean) | `access_survives` |
| `thm:survive` | [Survival](../lean/WeightedLoss/Survival.lean) | `displayed_bound` |
| `thm:survive` | [Survival](../lean/WeightedLoss/Survival.lean) | `supports_realized` |
| `thm:dispute` | [Disputes](../lean/WeightedLoss/Disputes.lean) | `consistent_iff` |
| `thm:dispute` | [Disputes](../lean/WeightedLoss/Disputes.lean) | `dispute_active` |
| `thm:dispute` | [Disputes](../lean/WeightedLoss/Disputes.lean) | `pivot_exists` |
| `thm:pareto` | [Frontier](../lean/WeightedLoss/Frontier.lean) | `pareto_below` |
| `thm:pareto` | [Frontier](../lean/WeightedLoss/Frontier.lean) | `frontier_union` |
| `thm:pareto` | [Frontier](../lean/WeightedLoss/Frontier.lean) | `frontier_profile` |
| `thm:pareto` | [Frontier](../lean/WeightedLoss/Frontier.lean) | `ready_exact` |
| `thm:search` | [Search](../lean/WeightedLoss/Search.lean) | `search_terminates` |
| `thm:search` | [Search](../lean/WeightedLoss/Search.lean) | `search_exact` |
| `thm:search` | [Search](../lean/WeightedLoss/Search.lean) | `search_calls` |
| `thm:search` | [Search](../lean/WeightedLoss/Search.lean) | `search_weighted` |
| `thm:covered` | [Network](../lean/WeightedLoss/Network.lean) | `network_covered` |
| `thm:restrict` | [Reach](../lean/WeightedLoss/Reach.lean) | `assign_covered` |
| `thm:local` | [GraphSearch](../lean/WeightedLoss/GraphSearch.lean) | `local_termination` |
| `thm:local` | [GraphSearch](../lean/WeightedLoss/GraphSearch.lean) | `local_refinement` |
| `thm:local` | [GraphSearch](../lean/WeightedLoss/GraphSearch.lean) | `network_search` |

## Scope

Lean checks the recursive LCA scores, profile recurrences, placement of the gene root, simultaneous resolution of a coordinate, exact frontier search, termination and call bound on a ranked graph unfolding. The manuscript identifies ordinary switched trees and derives the memoized runtime. The executable implementation is independently tested.

In [SearchDefs](../lean/WeightedLoss/SearchDefs.lean), a support includes the access list for the chosen occurrence of a subhost. The [network model](../lean/WeightedLoss/NetworkDefs.lean) uses a rank decreasing along arcs and a locally retained incoming edge at every nonroot vertex for each setting. Coverage permits the local search to use only the literals below the image of the gene root. The trace allows any conflicting frontier witness as the pivot. The output is the nondominated set with an attained representative for every nonnegative weight query.

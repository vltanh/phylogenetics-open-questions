# Lean claim map

| Manuscript scope | Lean declarations |
| --- | --- |
| Specific three-port theta graph and its weights | `theta_network` proves the graph is a binary network of level at most two. `witness_positive`, `witness_costs` and `witness_distinct` verify positivity, total weight 39 and distinct weighted isomorphism classes. |
| Graph paths underlying the incidence rows | `theta_paths_present` checks inclusion of the displayed simple paths. `theta_route_lengths` checks the ordered length formulas. |
| Exact solution on the theta for both centers | `twiceInverse_readings` and `readings_residual` prove the inverse and compatibility equations over the reals. `exact_theta_fibre` and `exact_unique_theta_fibre` enumerate all nonnegative real weight vectors for the stated path rows at the centers. `theta_witness_rows` checks realization of those rows, and `theta_fibre_total` gives total weight 39 on the ambiguous fibre. |
| Equal costs of the two possible assignments near the ambiguous center | `two_order_cost` proves that swapping the two specified (xy) entries in the inverse preserves its total. |
| Diamond nonattainment and positivity in recovery | `diamond_shrink`, `diamond_strict_lower` and `diamond_approaches` prove the path-sum and total-cost assertions on the diamond. `face_support` gives the strict positivity test for a finite convex hull. |

The manuscript proves that the path multiplicities force the displayed topology and lists all its routes. It also proves the complete open-cube statements, the cherry extensions, the topology bound, and the algorithmic and NP statements. The structural graphs, path certificates and recovery solver have separate exact checks. [Manuscript](docs/paper.pdf) · [Comparator](lean/palomar/WeightedPaths/comparator.json)

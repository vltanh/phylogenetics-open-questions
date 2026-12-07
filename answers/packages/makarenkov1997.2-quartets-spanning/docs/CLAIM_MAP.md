# Manuscript and Lean scope

| Manuscript statement | Lean coverage |
| --- | --- |
| Section 1, crossing-sum test | `crossing_iff_no_strict_quartet` gives the exact four-point comparison for real sums. Its premises describe the maximum-tie rule. The geometric identification with circular orders and splits follows the cited literature. |
| Theorem 1, threshold intervals | `greedy_iff_intervals` uses the finite set of labels of the path, its no-duplicate condition, and the symmetric ultrametric similarity. It compares every successor with every unvisited label and every threshold with every ordered triple. The manuscript gives the general spanning-tree optimization argument. |
| Theorem 2, hereditary criterion | `triple_greedy_max_iff` proves that the similarity inequality is equivalent to optimality of every greedy choice on distinct triples. The inequalities compare the greedy path with both other spanning trees of the triple. The manuscript gives the implication for arbitrary induced subsets and the anchored metric realization. |
| Theorem 3, order stability | `stable_greedy` shows that every perturbed greedy sequence is greedy for the true scores when all strict true gaps exceed twice the uniform distance error. The manuscript obtains the gap from the shortest internal edge, invokes circular-order equivalence, and supplies the boundary example. |
| Section 4, ordinary MST conversion | `nearest_region_cut` proves minimality across a cut from its nearest-leaf and additive-path premises. The manuscript proves connectedness of regions, reconstruction, quotient optimality, and linear arithmetic complexity. |

# Mathematical coverage

[The theorem map](docs/theorem-map.tsv) lists the numbered manuscript results, proof declarations and independent interface names. [The dependency table](docs/paper_routes.tsv) lists the references in each proof. The proof library is [PairwiseBlob](lean/PairwiseBlob).

## Graph and distance observations

| Mathematical object | Lean representation and boundary |
| --- | --- |
| Network and split | `Network.Model` uses a topological rank, a root, labelled terminal vertices with unique parents, and at most binary branching. A branching node has at most one parent. `Model.Split Y A` is a nonempty bipartition cut by one active arc in the ancestor graph on `Y`. |
| Paths and data | `Leg` records vertices and arcs of a directed path. `Trek` requires arms from a common peak meeting only at the peak. `Model.data` is the set of sums of real lengths over such paths. This definition drops multiplicities. |
| Separation | `split_of_separated` derives a bridge from intersection of mixed joined sets. The proof includes the doubled directed graph, the common dominator argument, the splice and the unique entering arc. |
| Recovery | `split_iff_balanced`, `split_iff_noisy`, `split_iff_clock` and `split_iff_clock_noisy` are equivalences between the graph split and tests on the data. Both approximation directions are required. A singleton lower side has no within-side comparisons. |
| Genericity | `Gap` tests sums of arc subsets when an internal arc occurs on only the second side. Extend the length array by zero on nonedges. `gap_generic_internal` permits any fixed background on the other coordinates. `gap_generic_affine` requires a nonzero witness for each possible contrast. `Gap.margin` gives a strictly positive margin. |
| Search | `Model.Split.candidate` and `Lower.candidate` identify a threshold that produces the desired side. The operation count follows in the paper from enumerating labels and integer thresholds. The Python implementation has independent tests. |
| Level-2 example | `Good.model` constructs graph models. `rows_eq_data` proves that the support of the parent recursion agrees with the up-down definition. `binary_collision` exhibits models with distinct split status and identical distance functions. `masses_equal` compares exact integer weights at every distance. The paper interprets the recursion as independent parent choice. The test suite sums explicit switchings independently. |

The graph target is the set of splits. Its conventional conversion to a reduced tree, removal of irrelevant ancestors, and subdivision to represent parallel arcs are graph interpretations. The nonclock generic equivalence applies when the separation condition holds. For a separated source and an unrestricted competitor the necessity test gives inclusion of the competitor's splits.

## Literal graphs and substitution

The level-1 examples use explicit arc indices, finite vertex sets, degree and rank checks, cuts of the underlying graph and path tables. The triangle `T` and its branching-hybrid partner `J` have different cuts. `linked_from_triangle` and `linked_from_joint` preserve positivity in both directions. `linked_distances` preserves each switching distance. `linked_profiles` compares the length weighted by any function of the descendant set, which includes each cluster indicator. Suppressing unary vertices, reading a weighted tree from clusters, and interpreting semigroup composition are background operations.

`transition_mul` and `path_transition` give the stationary path calculation, `pair_mixture` gives its affine average and `logdet_formula` computes the normalized determinant expression. `parity_expectation` uses an explicit finite sum over independent Klein group increments conditional on any root base. The usual interpretation of conditional independence, pruning a tree to a path, and reading a nonzero moment difference as inequality of laws are given in the manuscript.

The finite algebra compares a triangle and a four-cycle with a single inheritance parameter each. `fixed_criterion` eliminates the free mixture parameter for a specified placement. `order_criterion` handles every permutation of the leaf roles. `all_order_fourth_gap` gives the gap when the minimum pairing occupies the opposite positions. `open_obstruction` excludes every decoder of a function of the population coefficient array on the indicated region. `graft_preserves_equality` covers the exact decorated kernel identity. The path decomposition and persistence of a bridge under arbitrary pendant-tree grafting are hand arguments with independent finite graph checks.

The scope excludes a general stochastic-process formalization, nonclock coalescent identifiability and joint finite-sample fluctuations of empirical pair matrices.

# Paper–Lean correspondence and scope

The mathematical object is a genuine finite rooted tree. `Tree` carries leaf occurrence identifiers and a reference label at every internal node. `Labeling` is the dependent type of actual internal-node labelings, and `cost` sums actual metric edge lengths. `Unique` gives pairwise disjoint child leaf sets. No desired global cost bound is included in the tree data.

## Main statement map

Names are relative to `SteinerTopology`. The comparison targets use `SteinerTopologyChallenge`.

| Manuscript result | Canonical declaration | Meaning |
|---|---|---|
| Lemma 2.1 | `Tree.sample_rep_mem` | Every sampled representative is an actual input leaf of its subtree |
| Lemma 2.1 | `Tree.representative_injective` | Representatives of disjoint child subtrees have distinct identifiers |
| Lemma 2.1 | `Tree.sample_admissible` | Every realized labeling uses the literal source candidates |
| Lemma 2.2 | `Tree.sample_bound` | Constructed finite experiment satisfies the boundary-potential induction |
| Theorem 1.1 | `Tree.exists_candidate_bound` | An actual candidate labeling attains the weighted upper bound |
| Theorem 1.1 | `Tree.algorithm_bound` | The exact candidate objective obeys the same weighted bound |
| Theorem 1.1 | `Tree.algorithm_ratio` | A coefficient cap gives a ratio against any reference labeling |
| Corollary 3.1 | `Tree.root_degree_range_ratio` | Child counts in `[d,p]` off the root give the stated factor |
| Corollary 3.2 | `path_coefficient_envelope` | Mixed-degree paths have the finite-depth upper envelope |
| Corollary 3.2 | `pathCoefficient_replicate` | Constant-degree paths attain equality in that recurrence |
| Theorem 3.3 | `Tree.edge_candidate_bound` | Actual labels on the original two components survive root removal |
| Theorem 3.3 | `Tree.edge_algorithm_ratio` | Original-tree candidate objective has the stated ratio |
| Theorem 4.2 | `Tree.adaptiveFactor_lt_two` | Strict factor bound |
| Lemma 4.1 | `Tree.leaf_estimate` | Nearest representative |
| Theorem 4.2 | `Tree.adaptive_witness` | Boundary potential |
| Theorem 4.2 | `Tree.adaptive_candidate_bound` | Admissible labeling |
| Theorem 4.2 | `Tree.adaptive_algorithm_bound` | Weighted cost |
| Theorem 4.2 | `Tree.adaptive_algorithm_ratio` | Rooted ratio |
| Corollary 4.3 | `Tree.adaptive_edge_candidate` | Edge witness |
| Corollary 4.3 | `Tree.adaptive_edge_bound` | Weighted cost |
| Corollary 4.3 | `Tree.adaptive_edge_guarantee` | Original edge ratio |
| Example in Section 5 | `Tree.fan_gap` | Comparison with leaf factor |

## Domain

`Unique` distinguishes leaf occurrences in disjoint subtrees. `MedianSpec` requires an exact selector on nonempty subsets up to the budget. Use the actual leaf identifiers for its domain. `SmallMedianLeaf` specializes to the source convention of returning a leaf on singletons and pairs. A candidate label belongs to the original leaf set or is a selected subset median. A reference labeling is arbitrary. `algorithmCost` is the infimum over actual admissible labelings. There are finitely many on a finite input.

## Bounds

Theorem 1.1 and Lemmas 2.1 and 2.2 assume all internal child counts fit the budget. `Law.pi` builds the product distribution and `Law.exists_mem_le` supplies an outcome at most its mean. Corollary 3.1 exempts the root from the lower branching bound.

The Lean statements use actual leaf occurrences, arbitrary reference labels and a fixed exact median selector in a pseudometric space. Theorem 4.2 and Corollary 4.3 impose no degree cap. They give admissible witnesses, the weighted cost bound and a factor strictly below two for each finite tree. The star obstruction is a separate cited theorem. Child witnesses are chosen at the outgoing coefficient computed before labeling the vertex. The median branch averages the final representative choice over distinct child identifiers. The leaf branch cancels the label penalty and charges the minimum child distance at most its mean. Splitting distances at the child references closes the induction. A dummy root on an edge has coefficient one and the triangle inequality removes its label. Exact arithmetic checks compare every root position with independent candidate and unrestricted dynamic programs.

The formal tree has no unary vertices. Subdivision removal is explicit in Lean. Suppressing paths, inserting an endpoint label, identifying different rootings, sequence median computation and the Python runtime are paper arguments. The leaf baseline is cited from [Wang, Jiang and Lawler](https://doi.org/10.1007/BF01955679). The worst-case interpretation uses the [separate finite star theorem](../ravi1998.2-small-subset-median-barrier/lean/MedianBarrier/Ratio.lean) and the fact that a fixed choice belongs to the full tied pool. No claim of a uniform improvement for fixed budget follows from pointwise strictness.

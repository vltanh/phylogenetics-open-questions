# Review of the sparse LCA uniqueness criterion

## Source scope

[Hellmuth, Lindeberg and Moulton, arXiv v1](https://arxiv.org/pdf/2606.16963v1), Definition 7.1, retain ancestor comparisons between pairs sharing one leaf. Section 8, p. 15 asks when these observations and the labeled leaves determine the 2-regularization. Theorem 4.5 identifies that regularization with the inclusion Hasse DAG of singleton leaf clusters and unique pairwise LCA clusters. Proposition 7.6 recovers the full relation and those clusters under the promise that all pairwise LCAs are defined. The manuscript tests uniqueness among all DAGs with the exact sparse relation.

[Lindeberg et al., Theoretical Computer Science 1082, 116114](https://doi.org/10.1016/j.tcs.2026.116114), Theorems 31 and 44, give canonical realizability and closure for specified LCA constraints. Lemma 43 attaches two incomparable competing common ancestors for an unsupported pair. Theorem 53 covers specified incomparability between defined LCAs. In the exact sparse relation, the absence of one directed comparison permits the reverse comparison or an undefined LCA.

## Mathematics and executable checks

Anchoring and closure identify the least cluster containing each supported pair. Adding two incomparable competitors below all original clusters containing a missing pair makes its LCA undefined. Their two leaves are exactly that pair, so they create no new common ancestor for a different distinct pair. For a supported pair, finite minimality makes its unique LCA a descendant of every common ancestor. These facts establish both directions of the table-to-DAG correspondence.

The support of the exact relation is forced. The Horn implications obtained from the positive comparisons generate the least consistent table. Any further pair can be added with its two-leaf mask whenever the least table forces no new sparse comparison. A feasible mask enlargement triggers a single additional Horn implication. A changed mask must contain the added leaf and all rows equal to the enlarged row's original mask change, so that original cluster disappears. If an exact alternative exists, it either defines another pair or enlarges some row. That witness makes the corresponding single change feasible by monotonicity.

The runnable check exhausts feasible cluster tables through four leaves and validates witness DAGs by independent reachability and LCA extraction. It also checks every sparse input on three leaves and samples independently generated DAGs. The [recorded results](../checks/results.json) give the test outcomes. The decision procedure uses cached Horn closures and polynomially many bitset operations. Explicit witness construction uses vertex bitsets for the Hasse arcs.

## Lean scope

[Verified.lean](../lean/Regularization/Verified.lean) constructs the least cluster table, proves closure and forcedness, and verifies that a consistent view has an exact least table. It proves the single-deviation criterion for equality of cluster families across exact tables. The DAG realization lemma, the interpretation of regularization via the source theorem, and the executable complexity bounds are manuscript arguments.

The [frozen PR source](https://github.com/vltanh/phylogenetics-open-questions/tree/e3ea8ef2fe4ea5ef0f702233060a3e7d8fdb858f/answers/packages/hellmuth2026.5-reg2-uniqueness) includes the broader draft and its original archive. The frozen build fails to resolve decidable equality for pair masks and has unfinished proof bodies. The [kernel audit](../lean/scripts/Audit.lean) covers the declarations in this package.

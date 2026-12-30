# Source question and model boundaries

[Xu and Ané, Journal of Mathematical Biology 86, article 12](https://doi.org/10.1007/s00285-022-01847-8) ask in the introduction whether distance sets, logDet and other distances identify a network's tree of blobs. The catalogue identifier is `xu2023.3`. [The open text](https://arxiv.org/abs/2110.11814) gives the following conventions.

* Definitions 1 and 2 allow a hybrid with several children, unary vertices and parallel arcs. The branching-hybrid example uses that freedom. Its additional subdivision is inside the cycle.
* Definition 3 allows nonnegative lengths and positive inheritance probabilities. The counterexamples use positive lengths throughout.
* Definition 4 defines blobs by removing bridges. The reduced unrooted target retains distinct bridge splits. In the counterexamples the original trees of blobs have no degree-two vertices.
* Definitions 5 and 6 specify up-down paths. The distance sets here collect their distinct additive lengths. This matches the set-distance observable in [Bordewich and Tokac](https://doi.org/10.1016/j.dam.2016.05.011). Knowing the distribution of length at each pair gives every support when all parent choices have positive probability.

Theorem 8 of Xu and Ané gives a refinement from average distances under the stated bridge and blob assumptions. Theorem 10 locates refinements at polytomies on level-1 cycles. A resolution of a star and the star itself may admit a common refinement. The negative examples in this package target exact recovery.

[Allman, Baños and Rhodes](https://doi.org/10.1007/s00285-022-01734-2) and [Rhodes, Baños, Xu and Ané](https://doi.org/10.1016/j.aam.2024.102804) treat logDet under explicit clock and model hypotheses. In particular, [Section 6 of the latter](https://arxiv.org/abs/2402.11693) describes recovery under generic ultrametric parameters. The triangle and four-cycle pair collision here uses a nonclock displayed-tree mixture. Identifiability from a full site distribution, as studied for example by [Gross and Long](https://doi.org/10.1137/17M1134238), can coexist with equal pair marginals.

## Graph proof source

The [quarnet split package for `frohn2025.1`](https://github.com/vltanh/phylogenetics-open-questions/tree/3958f816365809628ae813cab9280a4e3cea2cd0/answers/packages/frohn2025.1-blob-query-complexity) is the source of the route, dominator, doubled graph, splicing and entry arguments. The local graph proof uses the intersection of mixed joined sets as the separation hypothesis. It needs neither a quarnet oracle nor observations coupling different pairs. The proof is part of this package's Lean build.

## Interpretation of genericity

For distance sets, each topology has an open dense set of separated internal lengths with pendant lengths fixed. Equality of data between separated binary networks forces identical reduced splits. A competitor outside that set can only have splits contained in the recovered system. A clock provides an independent route that allows tied heights.

For the substitution collision, the open set is in the triangle source parameters. Uniqueness against every interior competitor fails there. No generic statement about a four-cycle source follows. The fourth-order gap tests the distinction between population pair summaries and full site laws.

The counterexamples settle the unrestricted conjecture for the stated observations. They do not classify every possible distance statistic or every restricted model.

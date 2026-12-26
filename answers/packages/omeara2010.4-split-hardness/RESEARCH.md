# Species-split sources and model

| Source | What was checked | Effect on this contribution |
|---|---|---|
| [O'Meara 2010](https://doi.org/10.1093/sysbio/syp077), [open article](https://pmc.ncbi.nlm.nih.gov/articles/PMC5841455/) | Original score, strong duplications, missing genes, neutral lookup, default weight/cutoff, split-move question; especially pp. 62–64 and 69–70 | The displayed total-locus score uses a simulated lookup. The reductions use exact neutral probabilities. |
| [Author Brownie source](https://github.com/bomeara/brownie/tree/3b1f060492da05b7d5d78086268b744b5bc56287) | `brownie.cpp`, `GetTripletScore`, `ComputeTripletCost`, `PrepareTreesForTriplet`, `GetGTPScoreNew` | The represented-locus denominator depends on occupancy in each species. The padded reduction uses this denominator. |
| [CRAN RBrownie source](https://github.com/cran/RBrownie/tree/d6317d1f7980ebb65bd2bfc5a6e80a69c501849c) | Independent source distribution of the same score machinery | Source distribution for the score implementation. |
| [Ouangraoua–Swenson–Chauve 2011](https://doi.org/10.1089/cmb.2011.0108), [author PDF](https://www.cecm.sfu.ca/~cchauve/Publications/JCB_RCG10.pdf) | Minimum Duplication Bipartition and 2-approximation | The bipartition objective uses duplications alone. |
| [Complexity insights of the Minimum Duplication problem](https://www.sciencedirect.com/science/article/pii/S0304397514001315) (2014) | Colored-hypergraph-cut formulation and bounded-depth algorithm | The hypergraph reduction applies to the duplication objective. |
| [Chandrasekaran–Xu–Yu, Hypergraph k-Cut in Randomized Polynomial Time](https://chaoxu.prof/files/papers/hypergraph-k-cut-journal.pdf) | Weighted hedge-cut algorithm of bounded span | Prior cut machinery for bounded span. |
| [Zhang–Cui 2010](https://doi.org/10.1007/978-3-642-15294-8_25) | Abstract describing efficient deep-coalescence species assignment and integration into O'Meara search | Deep-coalescence species assignment optimizes a different objective. |
| [Fujisawa–Aswad–Barraclough 2016](https://doi.org/10.1093/sysbio/syw028), [full article](https://pmc.ncbi.nlm.nih.gov/articles/PMC4997007/) | Bayesian rooted-triplet score and dynamic program over a fixed guide tree | The dynamic program assumes a fixed guide tree. |
| [Garey–Johnson–Stockmeyer 1976](https://doi.org/10.1016/0304-3975(76)90059-1) | NP-completeness of **simple unweighted** Max Cut | The reduction starts with the decision problem for simple unweighted graphs. |
| [Ford–Fulkerson 1956](https://doi.org/10.4153/CJM-1956-045-5), [Edmonds–Karp 1972](https://doi.org/10.1145/321694.321699) | Standard nonnegative-capacity minimum-cut machinery | The pinned residual problem uses a standard minimum cut. |

The neutral lookup uses the number of shared labels after pruning. Comparing identical triplets therefore uses three labels even when a proposed species contains more samples. Each occurrence is a separate locus. A row of multiplicity `r` contributes `choose(r,2)` unordered pairs.

The root of `((A,B),A)` contributes a strong duplication because the mixed child already maps to the root. Terminal homogeneous events contribute none. The split calculation assumes an exact neutral probability of `1/3`. A realized Monte Carlo table can differ.

For total loci, the denominator is shared and the signed-cut oracle applies. For represented loci, the species-specific denominators vary with assignment. A threshold below one forces clone agreement, and disjoint padding edges give the gap needed to recover the original graph cut.

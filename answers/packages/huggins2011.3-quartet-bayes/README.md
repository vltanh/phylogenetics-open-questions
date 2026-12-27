# Quartet Bayes estimation on complete tree samples

Huggins et al. observed that optimizing empirical quartet risk over binary trees maximizes the sum of their exhibited quartet frequencies. The frequencies are jointly realized by the input trees, a condition absent from general quartet compatibility. Lafond and Scornavacca's Theorem 4 proves NP-hardness under that very restriction. Mirarab et al.'s Theorem 1 gives an exact dynamic program on a supplied family of allowed bipartitions for an unweighted input list. Weighting each input tree's contribution gives the same recurrence for a weighted sample. Using all possible bipartitions yields a global optimum. [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Original question](https://doi.org/10.1093/sysbio/syr021) · [Hardness](https://doi.org/10.4230/LIPIcs.CPM.2017.28) · [Algorithm](https://doi.org/10.1093/bioinformatics/btu462)

For unresolved outputs, the literal half symmetric difference in Huggins' Example 2 charges a half-unit for an unresolved four-set against a resolved one. Weighted quartet consensus agrees on binary trees. The separate project result lafond2019.3 treats the general penalty and includes the half-penalty specialization. The catalogue's arabbaygi2015.6 and davidson2015.9 already identify the same published hardness theorem. These results resolve the theoretical optimization question for binary decisions.

## Source bridge and checks

A quartet is an unordered pair of disjoint two-element taxon sets. A compatible nontrivial split system records its sides away from an anchor; a quartet is displayed exactly when an edge separates its two pairs. The bounded cardinality and laminarity conditions encode a binary tree. The input is an explicitly listed profile, with no duplication or missing-label ambiguity. [Definitions](lean/QuartetBayes/Defs.lean)

The four [library theorems](lean/QuartetBayes/Results.lean) prove the binary quartet count, the expected-loss identity, its binary specialization, and the four-leaf star cost. The binary count uses the maximal hierarchy of splits oriented away from the anchor. On each four-set, that hierarchy gives a separating edge and laminarity makes its induced quartet unique. The complexity proof and restricted dynamic program are cited results. [Palomar source](lean/palomar/QuartetBayes/)

Run `lake build` in `lean/` to build the library and its Palomar solution. From the package root, `python checks/verify.py` compares 6,384 exact rational risks on 4–6 taxa and checks the four-leaf star example.

OpenAI Codex researched the source bridge and wrote the note, statements and checks for the Formal Phylogenetics project. The original authors retain credit for the Bayes objective, exact algorithm and hardness proof.

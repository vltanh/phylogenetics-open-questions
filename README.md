# Quartet Bayes estimation on complete tree samples

Huggins et al. observed that optimizing empirical quartet risk over binary trees maximizes the sum of their exhibited quartet frequencies. The frequencies are jointly realized by the input trees, a condition absent from general quartet compatibility. Lafond and Scornavacca's Theorem 4 proves NP-hardness under that very restriction. Mirarab et al.'s Theorem 1 gives an exact dynamic program on any supplied family of allowed bipartitions. Using all possible bipartitions yields a global optimum. [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Original question](https://doi.org/10.1093/sysbio/syr021) · [Hardness](https://doi.org/10.4230/LIPIcs.CPM.2017.28) · [Algorithm](https://doi.org/10.1093/bioinformatics/btu462)

The dependency on binary output matters. With arbitrary outputs, the literal half symmetric difference in Huggins' Example 2 charges a half-unit for an unresolved four-set against a resolved one. Weighted quartet consensus agrees on binary trees. The separate project result lafond2019.3 treats the general penalty and includes the half-penalty specialization. The catalogue's arabbaygi2015.6 and davidson2015.9 already identify the same published hardness theorem. The present package cross-references them and claims a Literature resolution of the theoretical quartet-estimation question. No experimental comparison is claimed.

## Source bridge and checks

A quartet is an unordered pair of disjoint two-element taxon sets. A compatible nontrivial split system records its sides away from an anchor; a quartet is displayed exactly when an edge separates its two pairs. The bounded cardinality and laminarity conditions encode a binary tree. The input is an explicitly listed profile, with no duplication or missing-label ambiguity. [Definitions](lean/QuartetBayes/Defs.lean)

Four [library targets](lean/QuartetBayes/Results.lean) give the binary cardinality, literal loss identity, binary objective equivalence, and four-leaf star loss. The first, second and fourth have unfinished proofs. The third has an uncompiled script depending on the first two. All four Challenge proofs are intentional placeholders. Complexity and the ASTRAL algorithm are supplied by the cited primary literature. [Palomar source](lean/palomar/QuartetBayes/)

`python checks/verify.py` compares 6,384 exact rational risks across all 4-, 5- and 6-taxon topologies (including polytomies), under binary and mixed samples, with the frequency expression. It verifies the four-taxon expected losses exactly. The manuscript rendered twice under pdfLaTeX, and metadata, module and declaration signatures were checked statically. Lean, Comparator, kernel and axiom checks are deferred.

OpenAI Codex researched the source bridge and wrote the note, statements and checks for the Formal Phylogenetics project. The original authors retain credit for the Bayes objective, exact algorithm and hardness proof.

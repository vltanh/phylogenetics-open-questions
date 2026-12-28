# Prior-work audit

Question as catalogued in questions.tsv: Can a least-squares additive tree with no negative branch lengths always be found? Cavalli-Sforza and Edwards (1967), p.564, DOI 10.1111/j.1558-5646.1967.tb03411.x. Original scanned page inspected. Their gene-frequency distances are Euclidean; their discussion also allows other pairwise dissimilarities. We cover both interpretations.

Repository screening: main commit 1c274921c61b55d0fc9e338b1316b51c467b7685, catalogue blob 50a1da98a46b37e1828da75c20c819fc547e8276. Row open, no known/draft/work field. Searched all PR states and branches for exact question identifier, default-branch code for identifier; no hits. Broad negative/least-squares PR and nonnegative least-squares code search returned related crossing-split, calibration and minimum-evolution drafts but no exact global rejection theorem identified. Searches cannot exclude all unindexed work.

Literature queries: "least squares" phylogenetic "nonnegative" "polytomy" "optimal"; "least squares" "tree" "negative" "triangle inequality" "topology"; "negative branches" Cavalli Edwards; "ordinary least squares" "nonnegative" "tree metric" "optimal" topology; "least squares" "nonnegative" "refinement" "polytomy". Results checked:
- Original: https://matematica.unibocconi.eu/sites/default/files/media/attach/Cavalli-Sforza_et_al-1967-Evolution.pdf, p.564.
- Felsenstein (1997), https://doi.org/10.1093/sysbio/46.1.101: constrained alternating LS, not global rejection theorem.
- Desper and Gascuel (2004), https://academic.oup.com/mbe/article/21/3/587/1079580: Theorem 3 applies to BNNI and balanced/WLS formulas, a distinct criterion.
- Hosseini et al. (2022), https://onlinelibrary.wiley.com/doi/full/10.1002/net.22090: §2.3 establishes nonnegative pendant OLS under the triangle inequality and local NNI alternative with a positive replacement edge. §2.5 and §3 discuss heuristics to eliminate negativity; they do not assert the global equality proved here. Credit the pendant result explicitly.
- Xia (2007), https://pmc.ncbi.nlm.nih.gov/articles/PMC2674668/: signed/constrained fitting distinction.
- Desper (2002), Tree Fitting: Topological Recognition from Ordinary Least-Squares Edge Length Estimates: negative-edge recognition for wrong topologies under tree-metric input, not the general existence question.

No direct proof of the global statement was located. This is not an exhaustive bibliographic review, and novelty remains provisional. The proof and examples are self-contained.

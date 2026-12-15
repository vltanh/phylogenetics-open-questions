# Global search under Brownian contrast likelihood

`felsenstein1973.1` · Correlated Characters, p. 484 · [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-gene-tree/felsenstein1973/paper.pdf) · [Archived formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-gene-tree/felsenstein1973/questions.toml#L4)

For independent characters or a fixed whitening, the Appendix objective is the likelihood of contrasts. The [certificate](../../../answers/packages/felsenstein1973.1-brownian-global-certificates/README.md) bounds the gap for a proposed tree. A draft searches every form and contracted face by polynomial stationarity tests at fitted scale. It covers free variances and clock-constrained contrasts. The procedure returns a global optimum for distinct observations and detects unbounded likelihood for duplicates in these models.

The fitted determinant takes finitely many critical values even if optimal lengths vary continuously. The rectangle example has such a family. The search allows zero edge variances when the contrast covariance remains nonsingular. It assumes a specified character metric up to scale.

[Manuscript](../../../answers/packages/cavallisforza1967.6-clock-search/docs/paper.pdf) · [Search and verification](../../../answers/packages/cavallisforza1967.6-clock-search/README.md) · [Scope](../../../relationships/felsenstein1973.1--answer--cavallisforza1967.6-clock-search.json)

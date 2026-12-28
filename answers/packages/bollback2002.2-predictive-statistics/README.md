# Conditional posterior predictive tests for phylogenetic partition rates

Bollback proposed posterior predictive checks for rate differences across partitions. This package treats complete independent sites under a common site-pattern law. Conditioning on the pooled pattern counts gives a multivariate hypergeometric allocation law and an exact randomized test for each shared null parameter. The relative log-rate score maximizes local conditional power under the prior-marginal directional alternative. The range of pairwise mismatch proportions is consistent against a difference in fixed scalar rates on a stationary reversible tree with a positive path between the selected tips. [Bollback, Conclusions](https://doi.org/10.1093/oxfordjournals.molbev.a004175)

The null requires exchangeable columns within each shuffled set. The rate interpretation uses shared non-rate parameters. The manuscript describes the source precedents and the assumptions for the directional and mismatch analyses. [Manuscript PDF](docs/paper.pdf) · [TeX](docs/paper.tex)

Run `python3 -B checks/finite_check.py` for exact synthetic table masses, permutation variances, levels, derivatives and Bernoulli power. Run `python3 -B checks/oracle.py` to compare randomized score tests with exhaustive size-constrained linear optima and to test the conservative mismatch bound by direct binary allocations.

[Lean scope](LEAN.md) · [Standalone source archive](palomar-source.zip) · [SHA-256](palomar-source.zip.sha256)

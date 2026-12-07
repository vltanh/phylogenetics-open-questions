# Uniform edge insertion for split statistics

A local score on the two child clade sizes gives an additive statistic on a rooted binary tree. An exact transfer identity sums this statistic over all ways to insert a new leaf, including insertion on the stem above the root. Repeated insertions give an explicit conditional mean for symmetric polynomial scores from any prescribed starting tree. The quadratic and quartic imbalance scores have closed mean formulas from the single-leaf seed. [Manuscript](docs/paper.pdf) · [Source question, Section 5](https://doi.org/10.1007/s00285-022-01831-2)

The growth model preserves all occurrences of an insertion position. Starting from a single leaf and using distinct labels gives the uniform labelled-tree law. Bartoszek and colleagues give the unconditional quadratic mean in that model. [Theorem 5(a)](https://doi.org/10.1016/j.mbs.2020.108503)

Run `python checks/verify.py` for exact comparisons with enumerated insertion histories, including nonpolynomial scores and the published quadratic mean. Lean proves the insertion count, the one-step identity, finite-mode conditional means and the quadratic and quartic specializations. The general filtered diagonalization and the bridge to the uniform labelled-tree law are proved in the manuscript. [Proof scope](docs/REPORT.md) · [Source archive](palomar-source.zip)

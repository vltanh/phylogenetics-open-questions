# Clade and daughter covariances under biased splitting

The [PDA note](docs/PDA.md) specializes published clade probabilities and finite fringe-moment identities to uniformly sampled rooted binary labelled trees. The [draft manuscript](docs/paper.pdf) gives the local covariance formula for size-dependent Markov branching, the mixed-binomial recursion for independently drawn split fractions, the direct Catalan PDA formula, and the supported covariance ranks. [TeX source](docs/paper.tex)

The [verification report](docs/REPORT.md) identifies the manuscript results and the Lean proof scope. Run the exact-arithmetic check with `python3 -B checks/kernel.py`. In `lean`, run `lake build` and `lake env lean scripts/Audit.lean`.

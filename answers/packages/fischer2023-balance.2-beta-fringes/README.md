# Four-leaf clades under Aldous beta splitting

Conditional on the number of complete four-leaf clades in a Markov-branching tree, the balanced count is binomial. The [paper](docs/paper.pdf) derives the joint count law and an abundance bound for fixed-size clades throughout the finite Aldous parameter range above minus two. The estimator uses one tree and has a self-normalized Gaussian limit. The paper gives moment recurrences for a family of Sackin-based binary balance indices.

Run `python3 checks/beta.py` to reproduce the exact finite laws and moments. Run `lake build` and `lake env lean scripts/Audit.lean` from `lean/` for the checked declarations. The [verification scope](docs/REPORT.md) gives their hypotheses and [source attribution](docs/CREDITS.md) identifies the published results.

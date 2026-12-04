# Averaging guarantees for neighbor joining with inflated distances

This draft answers `mihaescu2009.2` from §6, p. 23 of Mihaescu, Levy and Pachter's [Why neighbor-joining works](https://doi.org/10.1007/s00453-007-9116-4). Let `μ` be the shortest internal edge of the true positive binary tree. If all errors are nonnegative and original cherry distances are exact, neighbor joining returns the full topology whenever the maximum row sum of errors is less than `2μ`. One inflated noncherry distance may approach `4μ`. The classical row shifts make the error on every newly formed cherry at most half the relevant original budget.

All ties are allowed below the strict thresholds. Metric examples show sharpness and a separate family has quadratically many inconsistent quartets despite correct topology recovery. The paper also gives the sharp signed absolute-row threshold `μ` and a linear program for finding a positive row certificate on a reference topology. A bound based solely on how many quartets are inconsistent remains open in this package.

Read the [paper](docs/paper.pdf), its [TeX source](docs/paper.tex), or the [research record](docs/RESEARCH.md). Run the synthetic checks with `python -B checks/verify.py` from this directory. The [submission notes](SUBMISSION.md) specify the pinned Lean draft, standalone source archive, and unfinished parts.

Radu Mihaescu, Dan Levy and Lior Pachter posed the question. OpenAI Codex assisted with literature review, proof development, exact checks and Lean statements under The-Anh Vu-Le's direction.

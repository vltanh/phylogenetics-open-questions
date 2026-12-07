# Averaging guarantees for neighbor joining with inflated distances

This draft addresses `mihaescu2009.2` from §6, p. 23 of Mihaescu, Levy and Pachter's [Why neighbor-joining works](https://doi.org/10.1007/s00453-007-9116-4). Let `μ` be the shortest internal edge of a positive binary tree. If errors are nonnegative and original cherry distances are exact, neighbor joining returns the full topology whenever the maximum row sum of errors is less than `2μ`. A single inflated noncherry distance can approach `4μ`. With signed errors, a maximum absolute row sum below `μ` suffices. The classical row shifts and group averaging give the bounds on newly formed cherries.

Metric examples show sharpness, and a separate family has quadratically many inconsistent quartets despite correct topology recovery. A linear program finds positive row certificates on a supplied reference topology. The guarantees require bounds on error magnitudes.

Read the [paper](docs/paper.pdf), its [TeX source](docs/paper.tex), or the [research record](docs/RESEARCH.md). Run `python -B checks/verify.py` and `python -B checks/verify_independent.py` for the exact examples and labelled-tree census. The [submission notes](SUBMISSION.md) describe the finite algebra in Lean and the packaged source.

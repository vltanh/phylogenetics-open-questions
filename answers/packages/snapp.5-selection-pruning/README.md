# Bernstein pruning for alternate population branches

This draft extends [snapp.5](../../../questions/snapp.5.json). It gives an exact finite branch operator for neutral multiple mergers and proves a finite-dimensional obstruction for polynomial selection. For selected processes, a growing degree cap permits deterministic likelihood evaluation. A parallel scalar calculation gives the omitted mass across all count patterns and bounds the error in each.

Read the [paper](docs/paper.pdf), [TeX](docs/paper.tex), and [research notes](docs/RESEARCH.md). Run `python -B checks/verify.py` from this directory to check the transformations and the omitted-mass identity on synthetic data using exact rational arithmetic in Python 3.10+.

The [standalone archive](submission.zip) contains the manuscript, implementation, and pinned Palomar source. The Lean draft has three unfinished proofs. [Submission documentation](SUBMISSION.md).

Bryant et al. posed the question and derived the neutral recursion. Cordero, Hummel, Schertzer, and Véchambre supplied the Bernstein-duality results. Codex drafted the finite-dimension obstruction, resulting tree algorithm, truncation and numerical certificates, and exact checks under vltanh's direction.

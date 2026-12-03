# Balanced cluster sizes in Bayesian concordance analysis

This draft answers `ane2007.5` by constructing two alternatives to the original concordance prior. A calibrated finite-cohort prior keeps the distribution of the number of observed histories, optionally together with the largest cluster size. It stochastically decreases the two-cluster gap or the gap between two minor clusters. A distinct-topology finite mixture gives the same conditional comparisons and remains consistent as loci are added or removed.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source and prior work](docs/SOURCES.md)
- [Exact prior and collapsed conditionals](checks/occupancies.py) and [synthetic checks](checks/verify.py)
- [Draft Lean alignment](docs/FORMALIZATION.md)
- [Standalone Palomar archive](submission/palomar-source.zip) and [SHA-256](submission/palomar-source.sha256)

Run `python -B checks/verify.py` on Python 3.10 or newer. The checks compare the collapsed updates against exhaustive assignments, compute the 100-locus example by exact rational arithmetic, and verify consistency of the distinct-topology mixture on small cases. The reported rank means are predictions of the priors. Data-driven selection of the shrinkage parameter and modeling of topological similarity are separate questions.

Cécile Ané, Bret Larget, David A. Baum, Stacey D. Smith and Antonis Rokas posed the question. The-Anh Vu-Le directed the work. OpenAI Codex developed the comparison, implementation, synthetic checks and draft Lean statements.

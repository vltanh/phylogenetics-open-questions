# The wrong CFN maximum-likelihood quartet at arbitrary pendant heterogeneity

Catalogue question [stefankovic2007.1](../../../questions/stefankovic2007.1.json) asks whether the short-internal-branch likelihood result holds at arbitrary admissible pendant heterogeneity. The draft proves this for CFN and gives the exact collapsed optimizer and a positive interval for the generating edge. [Original Figure 1 and Theorem 2](https://doi.org/10.1089/cmb.2006.0126)

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Rational certificate calculator](checks/projection.py) and [checks](checks/verify.py). Run `python checks/verify.py` from this directory. No external dependencies are needed.
- [Lean draft](lean/CfnProjection/Main.lean) and [standalone Palomar source](submission/palomar-submission.tar.gz) with [checksum](submission/SHA256SUMS). Seven Lean proofs remain unfinished. Lean and Comparator are deferred.

Daniel Štefankovič and Eric Vigoda posed the original question. OpenAI Codex derived and drafted the results under research direction from The-Anh Vu-Le.

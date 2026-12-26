# Joint calibration of constrained least-squares branch tests

Catalogue question [sanjuan2005.1](../../../questions/sanjuan2005.1.json) asks how testing several branches changes the significance threshold. The [paper](docs/paper.pdf) derives the joint Gaussian cone law on a fixed topology, gives two distinct five-taxon counterexamples to the source correction, and describes calibrated alternatives. [Sanjuán and Wróbel, p. 220](https://doi.org/10.1080/10635150590923308)

- [TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Verification script](checks/verify.py), which checks the weighted Gram matrix with rational arithmetic and certifies the 5% example with directed intervals plus a midpoint error bound
- [Lean draft](lean/BranchTests/Main.lean) and [Palomar source archive](submission/palomar-submission.tar.gz) with [checksum](submission/SHA256SUMS)

Install the pinned check dependency with `python -m pip install -r checks/requirements.txt` and run `python checks/verify.py` here. The standalone archive contains the paper, scripts, Lean sources, and pinned dependencies. Eight proofs in the Lean draft are unfinished. Lean and Comparator have been deferred.

Rafael Sanjuán and Borys Wróbel posed the question. OpenAI Codex derived and drafted the results under research direction from The-Anh Vu-Le.

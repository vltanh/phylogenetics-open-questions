# Adaptive skeletons for finite posterior surveys

This package addresses [bhatnagar2011.4](../../../questions/bhatnagar2011.4.json). Nayantara Bhatnagar and Elitza Maneva asked for a general way to choose skeletons from the current posterior law. OpenAI Codex derived the adaptive method, binary results, and exact implementation. The-Anh Vu-Le directed the research. [Original paper, Section 3.3, remark 3](https://doi.org/10.1137/090751244)

The method builds local simplexes from observed coordinate minima and uses a budgeted tree dynamic program to choose the support. It gives occupied-cell bounds for concentrated laws and compares its output with a feasible fixed-grid baseline. In the binary case, Monge chord costs give a faster knot algorithm that is globally exact for quadratic and convex piecewise-linear losses. Global optimization over unrestricted supports in higher dimensions remains open.

- [Paper (PDF)](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact implementation](checks/adaptive.py) and [checks](checks/verify.py). Run `python checks/verify.py` to verify binary optima by enumeration, the fixed-grid separation, and recursive Potts survey bounds.
- [Lean project](lean/) and [Palomar metadata](lean/palomar/AdaptiveSurvey/formalization.yaml)
- [Standalone Palomar source archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

Seven Lean theorem proofs are unfinished. The draft states the local survey construction, nested bounds, budgeted pruning characterization, Monge inequality, and breakpoint witness. The manuscript gives the algorithm analysis, covering estimates, and complete binary candidate reductions. Lean elaboration, kernel checking, and Comparator are deferred.

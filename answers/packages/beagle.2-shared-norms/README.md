# Shared sparse power bounds for certified Taylor parameter selection

This package addresses catalogue question `beagle.2`, the requested sharing and parallelization of neighboring power-norm calculations in BEAGLE Action. The algorithm certifies the exact least-work integer Taylor plan for the supplied thresholds, or returns a feasible plan with a lower bound on its optimum when the probe budget is reached.

- [Draft paper (PDF)](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source and prior-work audit](RESEARCH_NOTE.md)
- [Sparse rational reference](code/certified_taylor.py) and [verification record](VERIFICATION.md)
- [Draft Lean model](lean/SharedTaylor/Model.lean), [Palomar metadata](lean/palomar/SharedTaylor/formalization.yaml), and [standalone source archive](palomar-source.zip)

Run `python checks/verify.py` from the package root with Python 3.10 or later. The implementation uses only the standard library. Lean and Mathlib use the immutable revisions in `lean/lean-toolchain` and `lean/lake-manifest.json`. Lean and Comparator builds are deferred, and each of the seven solution proofs remains unfinished.

The-Anh Vu-Le directed the work. OpenAI Codex developed the draft argument, code, tests and Lean statements. Benjamin D. Redelings, April Wright, Karthik Gangavarapu, Yucai Shao, Filippo Monti, Wu-Min Deng, Shuo Su, Andrew Rambaut, Guy Baele, Philippe Lemey, Marc A. Suchard and Xiang Ji posed the source question.

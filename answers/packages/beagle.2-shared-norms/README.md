# Shared sparse power bounds for certified Taylor parameter selection

This package addresses catalogue question `beagle.2`, the requested sharing and parallelization of neighboring power-norm calculations in BEAGLE Action. The algorithm certifies the exact least-work integer Taylor plan for the supplied thresholds, or returns a feasible plan with a lower bound on its optimum when the probe budget is reached.

- [Draft paper (PDF)](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source and prior-work audit](RESEARCH_NOTE.md)
- [Sparse rational reference](code/certified_taylor.py) and [verification record](VERIFICATION.md)
- [Draft Lean model](lean/SharedTaylor/Model.lean), [Palomar metadata](lean/palomar/SharedTaylor/formalization.yaml), and [standalone source archive](palomar-source.zip)

Run `python checks/verify.py` from the package root with Python 3.10 or later. The implementation uses only the standard library. Lean proves the absolute-transpose column bound, exactness at common sign, monotone intervals, plan bracketing and certification, the blocking probe, and exactness after full inspection. The manuscript gives the probe and heap costs, sharpness example, and relation to the BEAGLE CPU selector.

Benjamin D. Redelings and coauthors posed the question.

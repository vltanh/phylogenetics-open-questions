# Exact local realignment for expected core-column recovery

This package addresses [richer2007.1](../../../questions/richer2007.1.json), the local secondary-structure refinement proposed for MALINBA on p. 60. Its objective is the expected fraction of complete reference core columns recovered, with a finite conditional model of the reference. It computes correctly normalized posterior rewards even when the reference core count varies. A constrained dynamic program rearranges selected rows inside a supplied window while keeping the other rows' projection. A separate certificate uses supplied lower and upper confidence bounds for the rewards.

The approach operates on a progressive merge output. Its guarantee is conditional on the reference distribution or reward intervals, and applies to the current set of rows. Calibration on proteins, integration with MALINBA v1.1, and improvement on BAliBASE 2.0 remain untested.

- [Paper](docs/paper.pdf), [TeX](docs/paper.tex), [primary-source audit](docs/SOURCES.md), and [credits](docs/CREDITS.md)
- [Python reference implementation](checks/solver.py) and [synthetic checks](checks/verify.py)
- [Draft Lean model](lean/CoreColumns/Model.lean), [proof targets](lean/palomar/CoreColumns/Solution.lean), and [Palomar mapping](lean/palomar/CoreColumns/formalization.yaml)
- [Standalone Palomar source](submission.zip), [release manifest](SUBMISSION.json), and [source checksums](SOURCE_MANIFEST.sha256)

Run `python checks/verify.py` and `python checks/package.py --check` with the standard library. The solver uses tuples of residue indices and `None` for gaps. A reference DAG uses topologically numbered vertices, shared start and finish, and a nonnegative weight for each form of every edge, core-marked or unmarked. Each path must emit a legal alignment, which keeps each indexed residue unique. Omitted reward-interval endpoints are treated as zero, so a genuinely unknown column should be given its actual uncertainty interval. [Verification scope](SUBMISSION.md)

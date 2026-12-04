# Faster closure for required and forbidden LCA constraints

This draft answers [ebert2026-constraints.1](../../../questions/ebert2026-constraints.1.json). A fact worklist computes exactly the four-rule closure in cubic time in the number of supported leaf pairs, or less on instances with few transitivity wedges. Strongly connected components replace the extra required-relation transitive closure in the validity checks. A dense realizing graph can be constructed without a Hasse reduction.

Closure membership is P-complete on already strictly realizable height-two required constraints with no forbidden constraints. Realizability under each of the three source conventions is P-complete with one forbidden comparison.

Read the [paper](docs/paper.pdf), [TeX](docs/paper.tex), and [research notes](docs/RESEARCH.md). Use `python -B checks/verify.py` in this directory for the exact fixed-point, graph witness and circuit checks.

The [standalone archive](submission.zip) contains the manuscript, prototype, checks, and pinned Lean draft. Three proofs are unfinished. [Submission documentation](SUBMISSION.md).

Ebert and Hellmuth posed the problem and supplied the closure and realization rules. Goldschlager proved the monotone circuit value complexity theorem used here. Codex drafted the agenda algorithm, reduction, and checks with project direction from vltanh.

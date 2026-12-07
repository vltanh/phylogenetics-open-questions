# Library consistency in Progressive POA

[PDF](docs/paper.pdf) · [TeX](docs/paper.tex) · [Standalone Palomar source](submission/source.tar.gz)

The construction uses the initial weighted residue-pair library and its T-Coffee extension to score matches between two partial-order alignment graphs. A library contribution is charged once, at the guide node where its endpoint sequences meet. Position-specific gaps and sequence weights are supported. The exact graph merge separates the two predecessor scans and returns paths whose matched-column quotient preserves all marked input threads.

Each fixed merge optimizes over all paths and move sequences on its given child graphs. The guide tree determines the progression of the merges.

Run `python3 checks/verify.py` to check routing, dynamic programming with weighted predecessors, and acyclicity of matched-column fusions. Lean verifies the unique guide crossing, pooling identity, predecessor factorization, matched-path order and acyclic quotient. The manuscript gives the boundary conditions, traceback and complexity analysis. [Credits and proof scope](docs/CREDITS.md)

From the bundled `lean/` directory, run `lake build` and `lake env lean scripts/Audit.lean`. [Comparator](lean/palomar/ConsistencyGraphs/comparator.json) · [Archive checksum](submission/SHA256SUMS)

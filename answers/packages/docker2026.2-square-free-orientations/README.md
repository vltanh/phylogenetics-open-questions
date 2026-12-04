# Non-transitive st-orientation on cubic graphs of girth at least six

This package addresses `docker2026.2`. It proves NP-completeness when the input is cubic and has girth at least six, with the source and sink designated as in the question. The proof modifies three edges of Döcker and Linz's fork gadget, verifies the local orientation constraint exhaustively, and uses two-port connections to build a reduction from positive NAE-3-SAT.

- [Paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source audit](SOURCE_AUDIT.md)
- [Graph constructor](checks/construct.py) and [independent certificate checks](checks/verify.py)
- [Lean definitions](lean/SquareFreeOrientation/Defs.lean) and [draft theorem statements](lean/SquareFreeOrientation/Main.lean)
- [Standalone Palomar source archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

Run `python checks/verify.py` from the package directory to check all 262,144 fork orientations, the wire graph and its orientation, and complete cubic graph builds for satisfying and unsatisfiable formula examples. The checks validate all 12 satisfying assignments of the six-variable example as orientations of the same graph with 3,088 vertices. A nine-variable unsatisfiable example yields a cubic girth-six graph with 4,838 vertices.

Run `python checks/construct.py instance.json` to construct the reduction graph. The JSON input lists `variables` and `clauses`; each variable occurs in exactly four clauses, and each clause has three distinct variables. An optional `assignment` map of Boolean values for string-labeled variables also produces the directed witness if it NAE-satisfies the formula.

The Lean draft covers the wire and fork certificates and the concrete reduction. Its graph numbering can differ from Python's. Six theorem proof obligations are unfinished. Lean elaboration and Comparator execution were deferred.

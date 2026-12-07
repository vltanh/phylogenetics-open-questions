# Exact binary phylogeny above logarithmic excess

The [manuscript](docs/paper.md) derives a conditional worst-case polynomial-time obstruction from sparse satisfiability. Its instances have an observed Hamming-radius-two centre and squared-logarithmic optimum excess. A separate statement treats every efficiently testable superlogarithmic upper envelope.

The Lean project verifies the finite private-coordinate construction. Its declarations establish the spanning budget equivalence, the exact increase in optimum edge cost and preservation of excess, and the radius-two bound on all padded terminal vectors. The sparse-SAT reduction and time bounds are manuscript arguments.

Run `python checks/verify.py` from this package to check tiny clause graphs and exact rooted cubes. The verifier uses the companion radius-two package's connected-set oracle. Both packages' checker sources are included in the archive.

From `lean/`, run `lake build` and `lake env lean scripts/Audit.lean`. The [Comparator configuration](lean/palomar/CubePadding/comparator.json) names the public statements. The archive checksum is recorded in [submission.sha256](submission.sha256).

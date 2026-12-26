# Faster closure for required and forbidden LCA constraints

A fact worklist computes the closure in time quadratic in the supported pair count plus the input size and the number of transitivity wedges. Strongly connected components handle the required relation checks. The full strict quotient order gives a realizing graph, with optional transitive reduction for the canonical Hasse DAG.

Closure membership is P-complete on strictly realizable height-two required constraints with no forbidden entries. Realizability under each of Ebert and Hellmuth’s forbidden conventions is P-complete with one forbidden comparison. [Question](../../../questions/ebert2026-constraints.1.json) · [Manuscript](docs/paper.pdf) · [Research record](docs/RESEARCH.md)

Run `python -B checks/verify.py` for the rule, graph witness and circuit checks. Lean verifies cross-rule factorization with preload, circuit valuation preservation and the forbidden-singleton obstruction. The [source archive](submission.zip) includes the manuscript, Python reference and pinned Lean project. [Reproduction instructions](SUBMISSION.md)

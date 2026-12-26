# Strong-duplication scores for unresolved gene trees

The [manuscript](docs/paper.pdf) computes the minimum and maximum Brownie conflict scores over binary refinements of a rooted soft polytomy for a fixed binary species tree and sample assignment. A sparse species-tree construction gives a minimizing binary refinement. Every integer between the endpoints is attained at a locus. [TeX source](docs/paper.tex)

The [scorer](src/strong_duplications.py) accepts a JSON profile with a nested binary species tree, nested gene trees, a sample-to-species map, and optional nonnegative locus weights. Leaf labels are strings. Weights may be rational strings or JSON numbers. Run `python3 -B src/strong_duplications.py checks/example.json` for an example and `python3 -B checks/verify.py` for the exact finite checks.

The [source audit](SOURCE_AUDIT.md) gives the Brownie, reconciliation, and Lean scope. In `lean`, run `lake build` and `lake env lean scripts/Audit.lean`.

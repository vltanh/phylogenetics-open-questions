# One simple dense triplet instance encodes two-tree hybridization

The [manuscript](docs/paper.pdf) gives a decision reduction to a single simple dense positive-triplet instance. It also gives an exact algorithm for hidden two-tree sources, parameterized by the number of ambiguous taxon triples. The [literature note](../vaniersel2011.7-dense-simple-complexity/README.md) gives the published optimization hardness. [TeX source](docs/paper.tex)

The [verification report](docs/REPORT.md) gives the scope of the arithmetic checks and Lean declarations. Run the finite checks with `python3 -B checks/verify.py` and `python3 -B checks/verify_hidden.py`. In `lean`, run `lake build` and `lake env lean scripts/Audit.lean`.

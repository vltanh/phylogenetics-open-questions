# Robust phylogenetic placement from incomplete edge weights

The [manuscript](docs/paper.pdf) gives sharp path-distance loss intervals, a minimax attachment point and an omitted-mass sensitivity path on a fixed backbone. It also treats per-group mass caps and taxonomic region weights. [TeX source](docs/paper.tex)

Run `python3 -B checks/jplace.py FILE.jplace QUERY` to analyze a query. `--top k` keeps the highest-weight returned rows. `--outside-fraction a` supplies an assumed weight outside the evaluated model. Both the outside weight and the omitted share of the evaluated model enter the tail budget. The adapter reads likelihood weight ratios by default and uses attachment-point distances. `checks/robust.py` supplies the capped and region routines for specified support groups.

The [source audit](docs/REPORT.md) gives the geometry, input conventions, and verification scope. Run `python3 -B checks/verify.py` for the finite checks. In `lean`, run `lake build` and `lake env lean scripts/Audit.lean`.

# Root-marker placement in a rooted agreement forest

The [manuscript](docs/paper.pdf) gives a linear-time traversal for listing the blocks of a fixed unmarked agreement forest that can receive the shared root marker. It also characterizes when the marked and unmarked optimum cut counts coincide. The input consists of rooted binary trees with identical bijective taxon labels and a feasible unmarked forest.

Run `python -B checks/verify.py` to check the [traversal](checks/marker.py) against direct span computations for small labelled trees. The [TeX source](docs/paper.tex), [scope and verification report](docs/REPORT.md), and [credits](docs/CREDITS.md) accompany the manuscript.

# A sharp quartet ambiguity for level-two borrowing networks

Two temporal seven-leaf WERN networks of girth six have the same rooted
clade union, and thus the same unrooted splits and QTC quartets, but
different unrooted labelled graphs. This answers part of
`warnow2023.4`: the quartet summary fails to identify the level-two
network. Seven is the first possible leaf count in the binary temporal
girth-six class, and common pendant grafts preserve the collision. The
homoplasy-free three-state pattern `ab | cd | efg` distinguishes the
full character supports of the examples.

The [paper](docs/paper.pdf), [TeX source](docs/paper.tex) and
[source audit](docs/PRIOR_WORK.md) state the graph and observation
conventions. A separate calculation gives equal one-origin laws with
history-dependent gain probabilities. The general full-law WERN 2023
identifiability question remains open.

Run `python3 checks/verify.py` for the exact verification. It tests the
two time assignments, nine switches per network, 34 common clades, unequal
graph distances, the three-state separation, equal conditional single-gain
laws, and all 97,200 relabelled placements in the six-port case.

The standalone [Lean source](lean) pins Lean and Mathlib and includes
Palomar Challenge and Solution files. Six theorem proofs have identified
`sorry` placeholders. The graph-classification, finite enumeration,
and bridge between pendant grafts and clade substitutions remain
formal proof tasks. Lean compilation and Comparator were deferred.
See [credits](docs/CREDITS.md).

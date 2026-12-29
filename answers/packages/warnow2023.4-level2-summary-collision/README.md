# A sharp quartet ambiguity for level-two borrowing networks

Two temporal seven-leaf WERN networks of girth six have the same rooted
clade union, and thus the same unrooted splits and QTC quartets, but
different unrooted labelled graphs. The quartet summary in `warnow2023.4` fails to identify the
level-two network. Seven is the first possible leaf count in the binary temporal
girth-six class, and common pendant grafts preserve the collision. The
homoplasy-free three-state pattern `ab | cd | efg` distinguishes the
full character supports of the examples.

The [paper](docs/paper.pdf), [TeX source](docs/paper.tex) and
[source audit](docs/PRIOR_WORK.md) state the graph and observation
conventions. A separate calculation gives equal one-origin laws with
history-dependent gain probabilities. The general full-law WERN 2023
identifiability question remains open.

## Partial observations

The pattern `ab | cd | ef` distinguishes the networks even if the state
at `g` is missing. With at most five observed leaves, a character has
at most two nonsingleton state classes. A split separating these
classes suffices for compatibility. Both networks display the same
splits, so no smaller observation distinguishes the supports.

## Verification

Run `python3 checks/verify.py` for the time assignments, switch and
clade enumeration, support restrictions, conditional gain probabilities
and six-port classification.

Run `lake build LevelTwoWern Palomar` in [lean](lean). The
[proofs](lean/LevelTwoWern/Main.lean) construct a connected state
assignment on the first network and exclude every extension of the
paired observations on the second. The graph classification, grafting,
clade union comparison and gain-law equality have unfinished proofs.
The manuscript gives the lower bound on the number of observed leaves.
See [credits](docs/CREDITS.md).

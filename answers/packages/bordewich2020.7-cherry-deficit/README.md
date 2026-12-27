# The complexity of displaying rooted trees in a binary tree-child network

The [Dagstuhl question](../../../questions/bordewich2020.7.json) asks whether one binary tree-child network on the given taxa can display all the input trees. A switching may be chosen separately for each tree.

Given a set of at least three rooted binary trees, deciding whether some binary tree-child network on the same taxa displays them all is NP-complete. Hardness holds for trees formed from two combs meeting at the root, with side branches that are leaves or cherries. For fixed cherry deficit $2n-3-c$, the draft gives a polynomial algorithm. A graph of individual cherry requests can be realized precisely when it is 2-degenerate.

See the [paper](docs/paper.pdf), [TeX source](docs/paper.tex) and [verification guide](docs/REPORT.md). Theorem 5 uses a growing set of trees. It does not settle the case of exactly three trees.

## Running the checks

From the package directory, run the following commands with Python 3 and the pinned Lean toolchain.

```sh
python3 -B checks/verify.py
python3 -B checks/gadgets.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

[The solver](checks/codisplay.py) accepts rooted trees as nested pairs of integer leaves. Each returned path lists its attachment targets in order from top to bottom. [The reduction](checks/reduction.py) uses signed integers for literals and taxa 0 and 1 for the ends of the combs.

Lean proves the reduction from triples of signed literals to co-display by a binary tree-child network, output size bounds, path normalization and expansion, the cherry characterization, and the completion and stage criteria. The manuscript supplies the complexity analysis, invokes the NP-completeness of 3-SAT, and proves the greedy scheduling rule.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness. The [comparison configuration](lean/palomar/CherryDeficit/comparator.json) and [statement map](lean/palomar/CherryDeficit/formalization.yaml) identify the targets.

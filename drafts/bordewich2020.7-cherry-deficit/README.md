# Recognizing tree-child display near the maximum cherry count

This draft advances `bordewich2020.7`, Dagstuhl §5.1 item 6. **Partial.** Given full binary trees on the same taxa, a single binary tree-child network displaying all of them can be found in polynomial time when the difference between the upper bound of (2n-3) cherries and the number of distinct observed cherries is bounded. The complexity with unrestricted cherry count remains open.

For individual cherry observations, the characterization is complete. One network can realize each requested pair as a cherry in some switching exactly when its graph of pairs is 2-degenerate. The construction takes linear time.

- [Four-page paper](docs/paper.pdf) and [TeX manuscript](docs/paper.tex)
- [Source and verification report](docs/REPORT.md) and [credits](docs/CREDITS.md)
- [Reference solver](checks/codisplay.py) and [independent exhaustive checks](checks/verify.py)
- [Lean model](lean/CherryDeficit/Defs.lean), [theorem drafts](lean/CherryDeficit/Results.lean), and [Palomar source](lean/palomar/CherryDeficit)

## Running the solver

Run `python3 checks/verify.py` from the package root. To call the solver, represent leaves by integers and binary forks by nested pairs.

```python
import sys
sys.path.insert(0, "checks")
from codisplay import codisplay, cherry_network

network = codisplay([((0, 1), 2), ((0, 2), 1), ((1, 2), 0)])
assert network is not None
cherries = cherry_network(range(4), {(0, 1), (0, 2), (1, 2), (1, 3)})
```

A witness maps each taxon to its list of outgoing attachment sites, from top to bottom. The taxon absent from all lists identifies the root component. Every other taxon appears twice, denoting the two incoming reticulation arcs to its component. Put the attachment sites along a path ending at the named taxon. The manuscript describes how to expand this representation to an ordinary binary network. An infeasible profile returns `None`.

The Lake workspace in `lean/` contains nine draft theorem targets. Eight library proofs are unfinished. Lean compilation is deferred.

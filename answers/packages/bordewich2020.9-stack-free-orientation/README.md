# Stack-free orientations with few leaves

This directory advances `bordewich2020.9` and the stack-free half of `huber2023-orienting.2`. **Partial.** Stack-free orientation can be decided in fixed-parameter time in the leaf count. The unrestricted complexity remains open.

For a binary network on (L) leaves and a budget of (s) arcs between reticulations, every topological prefix of a feasible orientation has at most (2L+s) crossing edges. A tree-decomposition algorithm computes the minimum number of stack arcs and returns a rooted orientation. The proof gives examples with just two leaves and arbitrarily large level.

- [Manuscript (PDF)](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Proof and verification report](docs/REPORT.md) and [credits](docs/CREDITS.md)
- [Reference implementation](checks/orient.py) and [independent enumeration](checks/verify.py)
- [Lean definitions](lean/StackOrientation/Defs.lean), [theorem drafts](lean/StackOrientation/Results.lean), and [Palomar source](lean/palomar/StackOrientation)

## Running the algorithm

From the package root, run `python3 checks/verify.py` for the exhaustive checks. The solver accepts undirected edges on integer vertices. Each vertex has degree one or three. The returned tuple contains the minimum, the selected root edge, and all directed arcs after subdivision. The root is the largest vertex identifier plus one. An infeasible input returns `None`.

```python
import sys
sys.path.insert(0, "checks")
from orient import minimum_stacks

minimum, root_edge, arcs = minimum_stacks([(0, 1), (0, 2), (0, 3)])
assert minimum == 0
```

Pass `decomposition=(bags, parents)` to use an existing tree decomposition. Each bag is a set of vertex identifiers. List each child before its parent and use `None` for the parent of the last bag. The solver validates coverage and connected occurrences. By default it uses minimum-degree elimination. Runtime depends on the width obtained. The paper's uniform FPT bound uses the cited treewidth approximation as a preprocessing algorithm.

## Lean and Palomar

The Lake workspace is in `lean/`. Palomar's challenge, solution wrapper, alignment metadata and comparator configuration are in `lean/palomar/StackOrientation/`. The nine theorem signatures have been compared statically. Eight library proofs remain open. Lean, the Comparator and kernel checks were deferred.

# Route ambiguity in rooted phylogenetic networks

The [paper](docs/paper.pdf) defines route ambiguity as the entropy of a root-to-leaf path conditional on its endpoint. The forward walk chooses children uniformly. The reverse walk chooses parents in proportion to the flow on their incoming arcs.

A topological pass propagates visit probabilities and yields the entropy formulas. Ambiguity vanishes exactly on rooted trees. Its local indegree bound is sharp precisely when the flows entering each vertex agree. A binary tree and a normal gall can have the same leaf probabilities and different route ambiguity. In the recursive level-1 model the paper characterizes feasible leaf counts for a prescribed number of galls.

[TeX source](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Scope](docs/REPORT.md) · [Credits](docs/CREDITS.md)

The companion [extremal manuscript](docs/extrema.pdf) studies a Sackin penalty and the maximum ambiguity at fixed resources on binary level-1 networks and their normal subclass. Its extremal arguments are mathematical proofs outside the Lean comparison. The catalogue question remains partial.

## Verification

Run the following in the package directory with the pinned toolchain and Mathlib, Comparator, NanoDa and verified Con-Ron.

```sh
python3 checks/ambiguity.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 checks/comparator.py lean
sha256sum -c MANIFEST.sha256
sha256sum -c submission.sha256
```

The [finite checks](checks/ambiguity.py) recompute the route and endpoint distributions independently, test equality at the local bound and compare greedy and exhaustive optimization on small component trees. Arc probabilities are rational and logarithms are numerical.

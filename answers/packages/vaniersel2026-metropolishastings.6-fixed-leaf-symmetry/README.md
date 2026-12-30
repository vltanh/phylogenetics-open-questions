# Symmetry is rare in binary phylogenetic networks

Under the uniform law on simple rooted binary topologies with fixed, distinct leaf labels, the probability of a nonidentity automorphism tends to **zero** at every fixed positive leaf count. This disproves the conjecture in [Section 4.1 of van Iersel et al.](https://arxiv.org/abs/2608.12430), catalogue question `vaniersel2026-metropolishastings.6`.

For `n ≥ 1`, `r ≥ 2` and `n + r` sufficiently large the probability is bounded above and below by absolute positive multiples of

```text
r(r - 1) / (n + r)^3.
```

This gives order `1/r` for fixed `n`. The probability also tends to zero as `n` grows for every rank sequence. Symmetry is impossible at ranks zero and one.

The total variation distance between uniform topologies and the law induced by forgetting internal labels has the same order. When the symmetric fraction is at most one half, this distance lies between one third of that fraction and the fraction itself. Allowing parallel arcs gives the same order for vertex symmetry. Permuting parallel copies alone does not count as moving a vertex.

* [Manuscript](docs/paper.pdf), [TeX](docs/paper.tex) and [source review](RESEARCH_NOTE.md)
* [Proof map](docs/FORMALIZATION.md), [Lean library](lean/FixedLeafSymmetry/) and [verification](VERIFICATION.md)
* [Simple census](census.py), [recorded counts](checks/results.json) and [multigraph checks](checks/multigraph.py)
* [Challenge](lean/palomar/FixedLeafSymmetry/Challenge.lean), [Solution](lean/palomar/FixedLeafSymmetry/Solution.lean), [Comparator](lean/palomar/FixedLeafSymmetry/comparator.json), [metadata](lean/palomar/FixedLeafSymmetry/formalization.yaml) and [source archive](submission/palomar-submission.tar.gz)

Run the census with Python 3.10 or later. The example reports the classes by automorphism order, their reciprocal weight and the weight with a marked contractible block.

```sh
python3 -B census.py 2 5
python3 -B checks/verify.py
python3 -B checks/multigraph.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/check_routes.py
```

The proofs use finite networks modulo leaf-preserving isomorphism. The uniform law counts each simple class once. Reciprocal weights and networks with parallel arcs enter only as intermediate counts. The [proof map](docs/FORMALIZATION.md) states the hypotheses of the separate counting tools and the scope of the examples.

[Apache-2.0](LICENSE)

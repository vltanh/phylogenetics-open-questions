# Sparse refinement of fragment placements with anchored distances

[Question](../../../questions/smirnov2021.3.json) · [Paper](docs/paper.pdf) · [Source](docs/paper.tex) · [Proof map](docs/REPORT.md) · [Tests](docs/TESTS.md)

Given the correct unrooted binary backbone topology and alignment, a centroid search infers the placement edge for each fragment. A sweep of observed ancestor depths constructs a unique positive-length binary topology or distinct compatible witnesses. For $b$ backbone leaves, $f$ fragments and $m$ supplied overlaps, it uses $O((b+f+m)\log(2+b+f+m))$ unit-cost operations and linear storage. Under stationary JC69, alternatives have the same law on every supplied mask. A separation bound allows estimated distances.

Exact additive distances suffice to locate fragments and recover each identifiable group on a binary backbone. The accuracy bound uses correctly aligned sites, shared JC69 branch lengths and separation. The method permits missing overlaps and estimates placement edges. Its operation count excludes discovering overlaps and computing distances from sequences.

## Using the solver

In [placement.py](checks/placement.py), `Backbone(edges).recover(fragments, overlaps, distance, gap=0)` takes undirected edges in a fixed reporting orientation, fragment labels, overlapping fragment pairs and a symmetric distance function. Use distinct hashable vertex names, a fixed edge order independent of the sample and all overlapping pairs within each attachment group. It returns attachment groups in order on each occupied edge. Each group contains a coordinate measured from its left reference leaf, a witness and an optional alternative. For a data-derived backbone, canonicalize the order first. With a positive separation gap, witness depths are ordinal. The guarantee requires the separation and distance accuracy in Theorem 4. With arbitrary noisy data a valid output may be wrong, and incompatible directions or levels can raise `Infeasible`.

For a group where tip and pair ancestor depths are already known, use [refine.py](checks/refine.py) directly. From `checks/` run the following example.

```python
from refine import refine

tree, alternative = refine({"a": 3, "b": 3, "c": 1}, {("a", "b"): 2})
assert alternative is None
tree, alternative = refine({"a": 3, "b": 3, "c": 3}, {("a", "b"): 2})
assert alternative is not None
```

## Verification

Lean proves the exact split and feasibility criteria, recursive identification up to child swaps, placement and error inequalities, clipped JC69 inversion and simultaneous error control from marginal concentration bounds. The manuscript supplies the additive path geometry, centroid and sparse algorithms, cost analysis, likelihood interpretation and application of Hoeffding's inequality. The Python implementation is tested separately.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

From the package root use Python 3.10 or later with PyYAML and the pinned Lean toolchain.

```sh
python3 checks/verify.py
python3 checks/benchmark.py
python3 checks/sequence.py
python3 checks/package.py
(cd lean && lake exe cache get && lake build && lake env lean scripts/Audit.lean)
```

[Lean guide](lean/README.md) · [Comparator](lean/palomar/FragmentRefinement/comparator.json) · [Standalone Lean archive](fragment-refinement-palomar.zip)

## Credits

Vladimir Smirnov and Tandy Warnow posed the question. The-Anh Vu-Le directed this work.

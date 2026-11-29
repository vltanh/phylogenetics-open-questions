# huber2022.3 · Recovering two-attachment blobs from shortest distances

Huber et al. conjectured that a binary unrooted level-two network is determined by its shortest inter-taxon distances exactly when its suppressed network contains no alt-path structure. **The conjecture holds.** The matrix determines the number of suppressed two-attachment blobs, or macarons, on each individual bridge split. Suppression gives a bijection between all realizations of the original matrix and all reduced realizations of the recovered core matrix. [Original conjecture, Section 6](https://arxiv.org/abs/2101.08580) · [Manuscript](paper.pdf) · [LaTeX](paper.tex)

For an internal bridge of the reduced tree, measure one three-point contrast at each endpoint, using one representative taxon in each incident branch. The integer part of each half-contrast equals its measured arm length plus zero or one. Their sum, minus the cross distance and the baseline length one, differs from three times the macaron count by at most two. Dividing by three recovers the exact count. This works even when both intrinsic half-contrasts equal 3/2.

## Running the normalizer

The standard-library implementation returns the reduced shortest matrix and a dictionary keyed by the leaf shore excluding taxon zero. On valid input it uses $O(n^3)$ integer operations and $O(n^2)$ storage. Distances and counts may have arbitrarily many bits.

```python
from normalize import normalize, reconstruct_compressed

# Two leaves, one bridge and three serial two-attachment blobs.
low = [[0, 10], [10, 0]]
core_matrix, counts = normalize(low)
assert core_matrix == [[0, 1], [1, 0]]
assert counts == {frozenset({1}): 3}

# If longest distances are also available, reconstruct the compressed graph.
high = [[0, 13], [13, 0]]
core_graph, counts = reconstruct_compressed(low, high)
```

The implementation imports the split routine and reduced reconstruction from the adjacent directory huber2022.1-level-two-distance-reconstruction. Keep both directories and vaniersel2020.2-distinct-network-distances from the same checkout. The independent test uses NetworkX for breadth-first distances on literal graphs. It checks 7,667 cases through fourteen taxa, a 101-digit run length and all six three-taxon cores for compressed extremal reconstruction.

```sh
lake build
lake env lean Audit.lean
uv run --no-project --with networkx==3.6.1 python verify.py
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

## What Lean checks

| File | Checked conclusion |
| --- | --- |
| SplitTransfer.lean | Passing split tests cannot cross. A candidate at one node gives a passing split on the isolated node, including all repeated-index cases. On the contracted incidence charts, the accepted shores are exactly the true clades. |
| PortNeighbors.lean | For every admissible three-strand length tuple and every marked theta port, there are two other distinct nearby ports. The strand relations realize simple paths of length at most two. |
| LimbDecoder.lean | Exact shift of the minimum three-point contrast, bounds on the local contribution, and the two decoding formulas for literal branch distance data. |
| Suppression.lean | Shortest and longest paths over a string of genuine diamonds between arbitrary graphs, recovery of the suppressed distance data, a bijection of realization sets on the recovered skeleton, and transfer of the alt-path characterization. |
| Spacing.lean | General integer spacing criterion and an explicit four-leaf counterexample with bridge lengths one and three in the alternative spacing-two model. |

The published inputs are the split theorem on each isolated reduced blob and the reduced alt-path characterization. The manuscript proves how a literal finite binary graph supplies its incidence charts and how the charts assemble into labelled isomorphism classes. Lean checks the combinatorial and metric deductions with those interfaces explicit. [Axiom audit](Audit.lean) · [Reconstruction code](normalize.py) · [Independent verifier](verify.py)

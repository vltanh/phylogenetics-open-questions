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

## The compared theorems

The [standalone Lean project](lean/lakefile.toml) depends on Mathlib alone. Its [Challenge](lean/palomar/MacaronSuppression/Challenge.lean) states three results for finite incidence charts. The [Solution](lean/palomar/MacaronSuppression/Solution.lean) proves them. The two relevant published inputs are Huber et al.'s Theorem 2 for the isolated reduced split test and Corollary 3 / Theorem 4 for reduced alt-path uniqueness. The manuscript supplies the identification of literal binary level-two graph isomorphism classes with these charts.

| Lean theorem | Conclusion |
|---|---|
| `normalize_from_distances` | The observed quartet tests recover the entire split family. The observed endpoint minima recover every nonnegative edge count. Subtracting their contributions recovers the reduced matrix entry by entry. |
| `suppression_bijection` | Projection to the core is a bijection between the expanded and reduced distance fibres. Its inverse retains the full count vector. Competing cores may start with different split families. |
| `reduced_obstruction_transfer` | An explicit reduced characterization of uniqueness by absence of an obstruction transfers to all decorated cores. The graph application takes the obstruction to be an alt-path structure. |

The isolated split test requires both shores to be nonempty. The formal proof constructs these witnesses before invoking the criterion. As a nontrivial existence check, `Tripod.starRecovers` constructs a three-way junction with an arbitrary number of macarons on each arm and proves exact recovery of its three shores and counts.

The outer project also proves crossing distances on literal diamond chains, unaffected exterior paths, nearby ports of admissible theta graphs and a counterexample for a different spacing convention. [Detailed formal correspondence](docs/REPORT.md) · [Credits](docs/CREDITS.md) · [Metadata](lean/palomar/MacaronSuppression/formalization.yaml) · [Axiom audit](Audit.lean)

From this directory, the following commands build the selected project and compare the three isolated Challenge statements to their independent proofs in Lean's kernel and NanoDa. The Apache-2.0 licence is included in that project. The local result is separate from the registry's hosted preflight and registration.

```sh
python scripts/check_challenge.py
cd lean
lake build
lake env lake comparator --config=palomar/MacaronSuppression/comparator.json
```

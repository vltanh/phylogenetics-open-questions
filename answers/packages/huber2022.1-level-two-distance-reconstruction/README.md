# huber2022.1 · Reconstructing level-two networks from extremal distances

The two matrices of shortest and longest simple-path lengths determine an explicit unrooted, binary, unweighted level-at-most-two network in **O(n³) time and O(n²) space** on the reduced class of Huber et al. The algorithm checks O(n) candidate bridge splits, then reconstructs the marked terminal pieces in O(n²) total time. It can also reject pairs of integer matrices that have no realization in the class. [Manuscript](paper.pdf) · [LaTeX](paper.tex) · [Original question, Section 6](https://doi.org/10.1016/j.dam.2021.09.026)

Each bridge must induce a distinct, nonempty split of the labelled leaves. A network in this class has at most 6n−10 vertices, with equality attainable for every n≥2. If blobs with two bridge attachments are allowed, two leaves suffice for graphs with 4t+2 vertices and extremal distances 3t+1 and 4t+1. An explicit output in that extension needs a size parameter beyond the number of leaves.

## Use

The reconstruction itself uses the Python standard library. Rows and columns index leaves 0 through n−1. The returned adjacency dictionary uses integer taxa and tuple-valued internal vertices.

```python
from reconstruct import reconstruct

# Three leaves attached to a triangle have distances 3 and 4.
shortest = [[0, 3, 3], [3, 0, 3], [3, 3, 0]]
longest  = [[0, 4, 4], [4, 0, 4], [4, 4, 0]]
network = reconstruct(shortest, longest)
```

The optional argument `verify=True` recomputes both matrices on the result using NetworkX biconnected components. The independent tests enumerate all simple paths on whole source graphs and check label-preserving isomorphisms. From this directory, run

```bash
uv run --no-project --with networkx==3.6.1 python verify.py
lake build
lake env lean Audit.lean
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

The tests cover 1,785 labelled one-node networks through six taxa, all 108 labelled two-node networks with four taxa, the two-leaf edge and 120 seeded examples through 13 taxa. The three-leaf recognition test compares all 21,952 integer matrix pairs in the admissible range against the six literal networks.

## Lean statements

This package uses Lean 4.37.0-rc1 and depends on the adjacent package [vaniersel2020.2-distinct-network-distances](../vaniersel2020.2-distinct-network-distances) for paths in graphs joined by a single bridge. All local declarations below belong to `LevelTwo`, with the serial example in its `SerialDiamonds` namespace.

| Declaration | Checked conclusion |
| --- | --- |
| `bridge_iff_filter`, `component_of_bridge` | For symmetric integer data the two four-index conditions factor into column equality and separated scalar bounds. A nonempty passing set away from a root of zero diagonal is a whole threshold component. |
| `splitSearch_iff`, `splitSearch_card` | An executable alternative split search over row-threshold balls returns exactly the nonempty passing shores away from the root. The finite output has at most n² entries and the construction considers only n² ordered-pair candidates. |
| `three_iff_ports`, `slotRows_bound` | On a literal graph with two leaves, distinct incident ports and four distinct displayed vertices, shortest distance three holds exactly when the ports are adjacent. There are at most 384 ways to assign and orient up to four ordered chains. |
| `expansion_iff` | For any exterior graph, a fitting piece realizes the entire original matrix upon attachment if and only if its socket-alone replacement realizes the entire residual matrix. This requires no injectivity premise. |
| `joinedEntry_spec`, `swapped_extrema` | The formulas for the doubled graph compute actual extremal simple-path lengths. A common internal matrix and a constant arm difference across labels preserve both extremal matrices when the pieces are exchanged. |
| `restrict_iso`, `socket_exchange` | An isomorphism fixing both copies of the labels restricts to the marked shore. With the source's injectivity on the two doubles and uniqueness of their connector split, fitting pieces are marked-isomorphic. |
| `firstMatch_correct` | For a finite list containing a match and an actual fitting piece, under the two graph premises above, the first match gives a marked-isomorphic piece and exactly its reduced distances for every exterior taxon. |
| `SerialDiamonds.literal_extrema`, `SerialDiamonds.vertex_count` | Every literal chain parameter gives the claimed shortest and longest path extremum and number of vertices. |

The manuscript proves the blob classification, completeness of the four-slot candidate list, iteration over the bridge tree, reduced order bound and complexity analysis. The Python program implements the cubic single-linkage version. The executable Lean split search visits one threshold ball per ordered pair. A dense-array implementation of that alternative takes quartic time. Huber et al.'s bridge criterion and extremal injectivity are cited external results. The predicate for the first-match theorem also permits zero residuals. Its conclusion applies to the positive residuals required by the implementation because the true attached piece has positive residuals.

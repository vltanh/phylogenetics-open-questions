# Recognizing forest-based networks of bounded level

**Catalogue question lafond2024.1 has an affirmative answer.** If each biconnected component contains at most $k$ reticulation vertices, forest-basedness can be decided in $2^{O((k+1)\log(k+2))}(|V|+|A|)$ time. For fixed level this is linear in the network size, even with arbitrarily many components, leaves or incoming arcs at a reticulation. [Draft paper](paper.pdf) · [LaTeX source](paper.tex) · [Lafond and Moulton, Section 7](https://doi.org/10.1016/j.tcs.2024.114907)

Removing the reticulations from each block leaves a forest. Adding them to the bags of a tree decomposition of that forest gives width at most $k+1$. Given a partition into induced paths ending at leaves, its paths can be colored using $k+2$ colors so that adjacent paths have different colors. The recognition algorithm searches for such a coloring by counting incoming and outgoing arcs of the same color at each vertex. This avoids enumerating the leaves as candidate endpoints across the network.

## Proof and verification

| File | Coverage |
| --- | --- |
| [PathColors.lean](PathColors.lean) | Proves the equivalence between the local degree condition and a partition into leaf-ending induced paths on finite topologically ordered DAGs. Each path is specified by the fiber of its terminal vertex. |
| [BlockBags.lean](BlockBags.lean) | Constructs the parent tree of the bags for one block, proves vertex and edge coverage and running intersection, and bounds each bag by an injection into $k+2$ slots. |
| [BlockGlue.lean](BlockGlue.lean) | Constructs a decomposition of the same width after joining blocks at a single shared vertex and iterates the construction. |
| [Palette.lean](Palette.lean) | Proves the bounded-palette equivalence directly from the tree-decomposition axioms, including the separator and color-extension arguments. |
| [BagMerge.lean](BagMerge.lean) | Proves both directions of the table recurrences for computing a bag from its own arcs, projecting a child, extending its message to the parent bag, merging degree contributions and accepting at the empty root. |
| [StateCount.lean](StateCount.lean) | Enumerates the $(4q)^b$ boundary keys for $q$ colors on a bag of size $b$ and proves that they represent all feasible degree and color data. |
| [recognize.py](recognize.py) | Computes the block decomposition and decides forest-basedness by the bag algorithm. |
| [verify.py](verify.py) | Checks decomposition axioms and compares decisions with independent exact cover by induced paths on all 1,100 forward-arc DAGs through five vertices. Also checks a reticulation of indegree 80 and a chain with 60 cyclic blocks. |

The paper applies the block-cut decomposition theorem and derives the running time from the table bounds. It also gives a qualitative fixed-parameter proof using Courcelle’s theorem. The Lean theorems use the standard library and build on Lean 4.19.0.

## Reproduce

From this directory, run the following commands with Lean and Python 3.11 or later available.

```sh
lake build
python3 -m venv /tmp/forest-level-env
/tmp/forest-level-env/bin/pip install networkx==3.6.1
/tmp/forest-level-env/bin/python verify.py
```

The recognizer reads a JSON object with a vertex count and directed arcs from standard input. This example has one sink and a shortcut across the only path that could cover all vertices. Its output is `false`.

```sh
echo '{"vertices":3,"arcs":[[0,1],[1,2],[0,2]]}' | /tmp/forest-level-env/bin/python recognize.py
```

Rebuild the PDF with two passes of `pdflatex paper.tex`.

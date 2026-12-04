# Counting distinct displayed trees in a tree-child network is #P-complete

This draft answers `semple2026.1`. Exact counting is #P-complete under polynomial-time oracle reductions even for triangle-free, partner-free binary tree-child networks. The reduction recovers every coefficient of a graph's independence polynomial from one displayed-tree count. [Manuscript PDF](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Source audit](SOURCE_AUDIT.md)

For a graph with $m$ vertices, the construction uses $m$ local reticulations and $q$ connector reticulations. If $K$ is at least two and exceeds the maximum degree, its count is $2^{m+q}I_G(-2^{-K})$. Rooted triples inside and across scaffold branches distinguish the switches that matter. Taking $K=m+2$ makes all signed coefficients recoverable by repeated exact division.

## Executable checks

Python 3.10 or later is sufficient. The first command checks all small labelled graphs on one to four vertices and runs the signed-digit decoder. The second prints a network and its connector count for the padded single-edge graph. Its displayed-tree count is 112. The third command decodes that value.

```sh
python checks/verify.py
python checks/reduction.py build 2 '[[0,1]]'
python checks/reduction.py decode 2 5 112
```

The checker enumerates 118,724 switchings for the small networks and the three padded decoding examples. It checks tree-child structure, absence of triangles, the exact shortcut list, disjointness and cardinality of switching fibers, and the independence-polynomial identity. It also checks the signed-digit decoder on the 30-vertex path using its explicit binomial coefficients. The exhaustive enumerator is for verification. The construction and oracle decoder run in polynomial time.

## Lean and Palomar

The Lean draft represents vertices and arcs of the constructed network, complete switchings, and displayed trees by their hierarchies of labelled leaf clusters. Six unfinished theorems cover the tree-child and triangle conditions, shortcuts, equality of the displayed trees, switching-fiber cardinalities, the counting identity and recovery of graph coefficients. The complexity-class and bit-complexity arguments are in the manuscript. Lean elaboration, compilation and the Comparator are deferred.

[Standalone source archive](submission/palomar-submission.tar.gz) · [SHA-256](submission/SHA256SUMS) · [Pinned toolchain](lean/lean-toolchain) · [Dependency manifest](lean/lake-manifest.json) · [Palomar metadata](lean/palomar/DisplayCount/formalization.yaml)

Charles Semple and Kristina Wicke posed the question. Sky Basire established the earlier compatibility and counting formula. The-Anh Vu-Le directed the research. OpenAI Codex (GPT-6.2) assisted with source review, the reduction, manuscript, runnable checks and Lean drafting.

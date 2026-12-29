# Isomorphism of two-leaf semidirected networks is GI-complete

**Catalogue question vaniersel2026-metropolishastings.8 has an affirmative answer.** General semidirected phylogenetic network isomorphism is polynomial-time equivalent to ordinary Graph Isomorphism (GI). Hardness holds with two fixed leaf labels and a stack-free rooting of height at most six. Only two reticulations have unbounded indegree. [Draft paper](paper.pdf) · [LaTeX source](paper.tex) · [Original question, concluding discussion](https://arxiv.org/abs/2608.12430)

Given a simple graph, make an undirected star whose spokes represent the input vertices. Each input edge gives its two endpoint spokes a common reticulation child. Two additional reticulations connect the construction to the two taxon labels. The hub and the terminals are identifiable in the mixed graph. Two spokes represent an input edge exactly when they have a common outgoing neighbor other than the terminals. Every input isomorphism extends uniquely, so the two constructions have the same number of automorphisms.

## Proof and verification

[Semidirected.lean](Semidirected.lean) proves the equivalence from an ordinary adjacency-preserving vertex bijection to a label-preserving mixed-network isomorphism and back. It verifies uniqueness of the extension to all internal vertices, identifies the reticulations by their parents, checks acyclicity by a layer function, and proves both semideorientation identities. The manuscript gives the polynomial reduction for GI membership and the time and size analyses.

[verify.py](verify.py) builds the directed rooting and then semideorients it independently. It checks each possible choice of root spoke, all 1,176 nonisomorphic pairs among the 49 simple graph types on three through five vertices, their automorphism counts, and a relabelled copy of every instance. The comparison sees only mixed adjacency and leaf labels.

From this directory, with Lean 4.19.0 and Python 3.11 or later available, run

```sh
lake build
python3 -m venv /tmp/semidirected-gi-env
/tmp/semidirected-gi-env/bin/pip install networkx==3.6.1
/tmp/semidirected-gi-env/bin/python verify.py
```

Two passes of `pdflatex paper.tex` rebuild the PDF.

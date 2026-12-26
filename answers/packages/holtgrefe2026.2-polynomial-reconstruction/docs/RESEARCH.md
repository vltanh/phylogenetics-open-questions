# Sources and computational checks

## Exact oracle model

The question is in [Holtgrefe, Huber, van Iersel and Moulton,
Section 5, page 15](https://arxiv.org/abs/2610.07855v1). Their
Definitions 2.1 to 2.3 specify binary semi-directed networks and
path-union restrictions with full suppression. Their Corollary 2.6,
Observation 2.7 and Lemma 3.2 give the bounded generator, crucial sets
and their restriction behaviour. Theorem 4.5(b) supplies level-three
encoding by quinnets. Remark 4.6 specifies the small-label convention.

[Huber et al.](https://doi.org/10.1007/s11538-025-01510-5)
justify suppression in Section 3, cover internal edges of a simple
network by excellent cycles in Lemma 5.4, and give level-two quarnet
encoding in Theorem 6.2. [Holtgrefe et al., Theorem 2](https://doi.org/10.1007/s12064-025-00453-8)
exclude undirected paths joining distinct reticulations. This makes
the local test for allowed up-down paths work.

[Frohn et al.](https://doi.org/10.1016/j.jcss.2025.103655)
give the nested quarnet identity, the split test and the unique stem
description in Observation 1, Lemma 1, Theorem 2 and Lemma 3. Their
Theorems 13 and 14 treat reconstruction at level one. The implementation
uses Theorem 2 with a distinguishing set from the known prefix.
[Deuten's thesis](https://repository.tudelft.nl/record/uuid%3A4b30854e-73c6-4cc4-beab-80299fc7f26e)
treats canonical forms from quarnet-splits and displayed quartets in
Theorems 1 and 2. The problem here uses exact full restrictions, with
all directed arcs retained.

## Checks

`checks/verify.py` runs end-to-end reconstruction on synthetic
networks and compares the answer with the generating mixed graph up
to label-preserving isomorphism. It tests nested restrictions, direct
and supplied-tree assembly, parallel suppression, stored-answer
replay, simple pieces and trees. Redirect its JSON output to
`checks/results.json` to reproduce the saved summary.

`checks/generators.py` starts from trivalent multigraphs, chooses
terminal positions on edges and orientations at the remaining vertices,
and rejects cycles of directed components or inadmissible root
components. It canonicalizes the shapes by permutations of the core
vertices and terminal vertices. The reference cardinalities are the
level-two classification and Lemma 4.2 of Holtgrefe et al.
Randomized decorations with a fixed seed exercise both the general
and simple algorithms. A separate check assigns one ordinary leaf
per edge side and tests every subset of size at least three for
monotonicity and for an improving single-leaf extension whenever
the rank is below full. This covers the stated decorations only.
The tests share the path-union implementation used to generate exact
answers. Their role is to check the graph algorithms on concrete inputs,
independently of Lean's finite interfaces.

`checks/exposure.py` orients the undirected components of decorated generators from a root and from their reticulation vertices. It enumerates directed paths and pairs their suffixes at the last common vertex. The test verifies cycle coverage for each terminal paired with another leaf, compares three-leaf reductions with the mixed-graph path union, and checks the survival conditions at single and overlapping cycles.

# Recovering the cut-arc decomposition from trinets

**Claimed** for `vaniersel2014.3`. The draft gives a polynomial algorithm that recovers the tree of biconnected components of a recoverable rooted binary network from its complete induced trinet table. It returns every cut arc in that tree, including multiplicities when multiple arcs carry the same leaf set. It also gives the ordered shapes of the one-exit components and the local trinet table for every branching component. Two- and three-exit shapes are recovered in full. Published four-leaf examples show that components with four exits can have the same trinet table even when their unlabelled shapes differ. [Original question and Theorems 1–2](https://doi.org/10.1007/s00285-013-0683-5) · [Unlabelled example, Theorem 2](https://doi.org/10.1093/sysbio/syu076)

- [Draft paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Python algorithm](code/decompose.py) and [executable checks](code/check.py)
- [Draft Lean definitions](lean/TrinetDecomposition/Defs.lean), [targets](lean/TrinetDecomposition/Results.lean), and [standalone Palomar source archive](palomar-source.zip) with [SHA-256](palomar-source.zip.sha256)
- [Verification and statement scope](docs/REPORT.md) and [credits](docs/CREDITS.md)

Run `python -B code/check.py` from this directory with Python 3.10 or newer. It compares recovery from independently numbered trinets with direct bridge decompositions of 201 synthetic or published networks, covering 5,897 trinets. The public `decompose(trinets)` function takes a dictionary keyed by three-label frozensets, with a `Network(root, arcs, leaves)` as each value. Each branching component returns its representative-to-exit map and restrictions on representative labels. The input must be the complete induced table of a recoverable binary network.

The Lean targets express restriction transitivity, shortest-trace correctness, and the existence of a decoder correct for every input witness. All three library proofs are unfinished. The polynomial running-time proof is in the paper. Lean compilation, Comparator and NanoDa are deferred.

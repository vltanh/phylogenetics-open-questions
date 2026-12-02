# Gamma Cox Poisson indel process

The draft answers `pip.5` by assigning independent gamma insertion intensities to branches and to the root atom. The marked point process gives a fixed-alignment likelihood. Grouping columns by the MRCA of their nongap leaves makes gamma integration an exact polynomial recursion on the tree. Ordered blocks give rates that vary jointly by branch and by alignment region, even when the region boundaries are unobserved.

- [Paper (PDF)](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Model and citations](docs/SOURCES.md)
- [Exact checks](checks/verify.py) run with `python3 checks/verify.py`
- [Lean draft and target map](LEAN.md)
- [Standalone Palomar source](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256)

The likelihood is for a designated rooted tree, positive branch lengths, and an observed ordered homology alignment. The root is part of the model. The paper gives a single-block arithmetic bound after the ordinary pruning quantities are computed. It leaves empirical performance and integration over homology alignments open. The check compares the recursion with direct source enumeration for 705 column multisets and 20 block sums using one-letter examples and exact rational arithmetic. The Lean declarations are uncompiled and have five explicit proof holes.

Bouchard-Côté and Jordan posed the question. The-Anh Vu-Le directed the work. OpenAI Codex developed the derivation and drafted the manuscript, checks, and Lean statements.

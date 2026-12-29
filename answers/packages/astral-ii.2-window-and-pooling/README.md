# Short windows and pooled gene alignments in quartet species-tree inference

This draft addresses `astral-ii.2` from Section 7, p. i52 of Mirarab and Warnow's ASTRAL-II paper. It proves finite error bounds for deterministic windows in the multispecies coalescent with recombination and an equal-site-budget comparison for a two-segment quartet model.

An increasing number of sites in a shrinking window gives a consistent ASTRAL-II pipeline under fixed clocklike Jukes–Cantor parameters and independent loci. In a separate fixed-CFN-emission model, exact checks compare the local plurality accuracy of pooling two segments against voting separately.

- [Manuscript PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source audit](docs/SOURCES.md)
- [Exact rational checks](checks/verify.py), run with `python checks/verify.py`
- [Lean draft](lean/WindowPooling/Main.lean) and [standalone Palomar source archive](palomar-window-pooling.tar.gz)

The Lean draft and Palomar challenge and solution state 13 unfinished obligations. They cover the finite vote formulas, inequalities and limiting response comparison. The recombination genealogy and the stochastic concentration and normal-limit arguments are in the manuscript. The archive contains the pinned Lean project, source files and Comparator metadata. Lean and Comparator compilation were deferred.

The window theorem assumes increasing site density and independent sampled loci. The exact pooling comparison uses independent segment topologies and fixed symmetric emissions. Window selection on actual alignments, and accuracy with dependent segment genealogies at fixed site density, remain open.

Siavash Mirarab and Tandy Warnow posed the question. The-Anh Vu-Le directed the research. OpenAI Codex (GPT-6.2) assisted with the manuscript, exact calculations and Lean draft.

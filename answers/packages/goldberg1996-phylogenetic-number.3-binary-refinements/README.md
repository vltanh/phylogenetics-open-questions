# Root conditions and refinement algorithms for binary phylogenetic numbers

[Paper PDF](docs/paper.pdf) · [TeX source](docs/paper.tex) ·
[Lean draft](lean/BinaryBudgets/Main.lean) ·
[Standalone Palomar metadata](lean/palomar/BinaryBudgets/formalization.yaml)

Goldberg et al. ask for the complexity of binary \((1,2)\)-phylogeny and
\((2,2)\)-phylogeny in §7, p. 135, item (iii). The two bounds count
components of states zero and one. Their unrestricted model allows
new ancestral labels. [Original article](https://doi.org/10.1016/S0166-218X(96)00060-1)

Exchanging states gives equivalence between persistent phylogeny and
\((1,2)\)-phylogeny with a common all-one vertex. Four taxa suffice to
separate it from unrestricted \((1,2)\)-phylogeny. This gives the precise
scope in which the existing Dollo-1 algorithm claim applies.
[Dollo-1 preprint](https://arxiv.org/abs/1611.01017v2)

For either binary bound, the draft gives an exact algorithm when a designated
set of \(h\) characters may violate convexity and the other characters must be
perfect. It enumerates bounded contracted trees on the exceptional profiles
and checks compatibility of their leaf splits with the fixed perfect
characters by a mask dynamic program. It runs in \(2^{O(h^2)}\)
times a polynomial and permits arbitrary multifurcations in the scaffold.
The unrestricted complexity questions remain open here.

The standard-library check exhausts all 15 rooted binary four-taxon trees
for the separation and independently enumerates assignments on 96 exact
mask instances.

    python3 checks/check.py

The pinned Lean and Palomar files state the root equivalence, obstruction,
mask lemma and exact quotient characterization. The dynamic program and
complexity analysis are in the manuscript and reference check. Four Lean
proofs are explicit unfinished obligations. Lean and Comparator compilation
are deferred.

The original question is by Leslie Ann Goldberg, Paul W. Goldberg,
Cynthia A. Phillips, Elizabeth Sweedyk, and Tandy Warnow. OpenAI Codex
developed the draft with research direction from vltanh.

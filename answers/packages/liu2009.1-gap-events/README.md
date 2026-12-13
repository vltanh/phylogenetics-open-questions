# Event-aware phylogenetic scoring for whole-block deletions

Partial answer to [liu2009.1](../../../questions/liu2009.1.json), the call in Liu et al. (2009), Section 5, p. 19, for two-stage phylogeny inference to use gap events.

Each ancestral block is independently retained or lost as a unit. The block mask has one likelihood factor, while the observed residues contribute independently given that mask. The manuscript gives an exact sum over latent block boundaries, a rooted recovery formula and finite error bounds, and a positive-probability JC69 quartet example where each of the two column-based alternatives increases Bayes error. The model assumes correct homology and independent, disjoint loss units. Insertions and overlapping indel histories remain open in this answer.

- [TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Independent finite checks](checks/verify.py), run with python3 checks/verify.py
- [Draft Lean definitions](lean/GapEvents/Defs.lean) and [targets](lean/GapEvents/Main.lean)
- [Standalone Palomar source](submission.zip), with [SHA-256](submission.zip.sha256)

The seven Lean targets cover the mask factorization, latent segmentation sum, recovery of rooted depths, weighted triplet bound, effective sample size and exact quartet computations. The manuscript also gives the geometric-duration shortcut, uniqueness of the rooted tree from all rooted triplets and the decision-theoretic interpretation of the quartet odds. The seven proofs in Main and the corresponding challenge proofs are unfinished. The Solution declarations forward to Main. Lean and Comparator execution were deferred. The toolchain and dependency revisions are pinned.

Kevin Liu, Serita Nelesen, Sindhu Raghavan, C. Randal Linder and Tandy Warnow posed the original question. The-Anh Vu-Le directed the research. OpenAI Codex developed the proofs, checks and draft formalization.

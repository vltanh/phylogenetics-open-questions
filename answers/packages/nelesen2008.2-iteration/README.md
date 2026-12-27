# A persistent wrong cherry in iterative fixed-tree alignment and likelihood

Partial answer to [nelesen2008.2](../../../questions/nelesen2008.2.json), the iterative FTA and likelihood question in Nelesen et al. (2008), Section 4, p. 35.

For every taxon count, a guide just one NNI from the generating tree can retain a wrong cherry through every exact iteration. The likelihood bounds use only four- and five-taxon restrictions and have a uniform margin with positive finite fitted branch lengths. The paper also bounds strictly improving ancestral replacements in a single FTA phase. Typical accuracy, Probtree start behavior and the historical implementation's larger-scale runtime remain open.

- [TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Exact finite checks](checks/verify.py), run with python3 checks/verify.py
- [Draft Lean definitions](lean/GuideIteration/Defs.lean) and [statements](lean/GuideIteration/Main.lean)
- [Standalone Palomar source](submission.zip), with [SHA-256](submission.zip.sha256)

The six unfinished Lean obligations cover the exact affine update, likelihood bound, positive-probability initial pair, persistent wrong cherry and the single-phase count and length bounds. The one-consensus-change argument, runtime calculation and finite certificate details are in the manuscript. Lean and Comparator execution were deferred. The toolchain and dependency revisions are pinned.

Serita Nelesen, Kevin Liu, D. Zhao, C. Randal Linder and Tandy Warnow raised the question. The-Anh Vu-Le directed the research. OpenAI Codex developed the extension, exact checks and Lean draft.

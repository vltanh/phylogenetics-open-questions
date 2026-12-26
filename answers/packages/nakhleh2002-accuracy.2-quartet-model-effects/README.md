# Transition bias and site-rate variation in quartet recovery

This draft advances [nakhleh2002-accuracy.2](../../../questions/nakhleh2002-accuracy.2.json). It computes local recovery probabilities for neighbor joining with matched distances and for quartet parsimony. At the Figure 6 diameter scale, the benchmark transition bias and gamma rate variation each reduce recovery in the equal-pendant quartet model. At sufficiently large fixed pendant lengths the continuous-gamma comparison with homogeneous Jukes–Cantor reverses.

- [Manuscript PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source audit](checks/source-audit.md) and [rational interval checker](checks/verify.py)
- [Lean draft](lean/QuartetModelEffects/Main.lean) and [proof inventory](LEAN.md)
- [Standalone pinned Palomar source](submission.zip) and [SHA-256](submission.zip.sha256)

The relationship is Partial. The paper does not decompose average error on the large nonultrametric trees, or analyze disk-covering and Weighbor. OpenAI Codex derived the quartet results and drafted the manuscript, checker and Lean source under The-Anh Vu-Le's direction. Nakhleh et al. posed the question.

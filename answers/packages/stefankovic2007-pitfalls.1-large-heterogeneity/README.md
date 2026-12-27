# Likelihood inconsistency at large quartet heterogeneity

This draft treats the CFN and Jukes–Cantor versions of the Figure 2 equal mixture. It proves strict homogeneous likelihood preference for the wrong quartet in explicit parameter regions up to the maximum admissible heterogeneity. The generating model has the original common topology and the same internal probability in both components.

In CFN the conditional sign means on each competing split form a rank-one array. The resulting likelihood bound applies whenever the two readily computed fidelity combinations satisfy the displayed inequality. In Jukes–Cantor the exact integer certificate covers the five-dimensional fitting cube at the limiting mixture in 5,401 boxes. A decomposition of nearby generating laws gives a strict witness at positive internal lengths and interior parameters.

The original Supplemental Theorems 1 and 2 cover sufficiently small heterogeneity. Remark 3 also gives a CFN equality for all admissible heterogeneity. Two separate catalogue drafts characterize the small-heterogeneity crossings. The new regions at the opposite end leave the intermediate range and the general crossing problem open. [Original source](https://doi.org/10.1080/10635150701245388) · [CFN follow-up](https://github.com/vltanh/phylogenetics-open-questions/pull/1308) · [JC follow-up](https://github.com/vltanh/phylogenetics-open-questions/pull/1316)

- [TeX](docs/paper.tex) and [PDF](docs/paper.pdf).
- Run `python3 checks/verify.py` for the integer cover, 800 independent probability-numerator comparisons, and the rational bounds giving explicit interior regions.
- [Lean definitions](lean/LargeHeterogeneity/Model.lean) and [six draft statements](lean/LargeHeterogeneity/Results.lean) cover the binary inequality, corner bound, and the two strict profile comparisons with their explicit subregions. The six proof bodies remain unfinished.
- [Pinned standalone source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS). The Lean source pins Lean v4.37.0-rc1 and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Lean compilation and Comparator are deferred.

Daniel Štefankovič and Eric Vigoda gave the mixture and posed the question. The-Anh Vu-Le directed the investigation. OpenAI Codex derived the bounds and prepared the integer certificate, manuscript and Lean draft.

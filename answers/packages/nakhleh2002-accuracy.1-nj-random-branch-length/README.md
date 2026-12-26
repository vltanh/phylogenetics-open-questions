# Fixed-accuracy sequence lengths for neighbor joining on random trees of bounded height

This draft partially answers [nakhleh2002-accuracy.1](../../../questions/nakhleh2002-accuracy.1.json). Neighbor joining with the Kimura two-parameter plus Gamma correction reaches every fixed RF accuracy below one with logarithmic sequence length on crown-conditioned birth–death trees. When backward-Yule waiting times are rescaled by the realized crown age, the upper bound is cubic in the logarithm. Both results allow fixed bounded departures from the molecular clock. Any estimator requires at least logarithmic sequence length above accuracy two thirds in both exchangeable models.

The paper distinguishes the two legacy `r8s` distributions and states both mean-accuracy and fixed-confidence bounds. The original simulation command and the rates for Weighbor, greedy parsimony, and DCM-NJ+MP remain open.

- [Paper PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Sources and prior-work audit](docs/SOURCES.md)
- [Draft Lean](lean/RandomBranchNJ/Main.lean) and [standalone Palomar source](palomar-random-branch-nj.tar.gz)

Run `python checks/verify.py` for the ranked-history, birth–death, permutation and Gamma-distance checks. The archive contains the pinned Lean toolchain and Mathlib manifest, Challenge and Solution sources, Comparator configuration and v0.4 metadata. Eleven Lean proof obligations remain unfinished, and the stochastic model and neighbor-joining radius are identified as manuscript bridges. Lean and Comparator compilation were deferred.

Luay Nakhleh, Bernard Moret, Usman Roshan, Katherine St. John, Jerry Sun and Tandy Warnow posed the question. The-Anh Vu-Le directed this work. OpenAI Codex (GPT-6.2) assisted with the mathematical draft, finite checks and Lean statements.

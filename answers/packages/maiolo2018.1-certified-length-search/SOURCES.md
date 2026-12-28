# Sources and scope audit

Checked 2026-11-29. This record reports targeted source review, not an exhaustive novelty certification.

## Original question and exact objective

1. Maiolo, Zhang, Gil, Anisimova (2018), *Progressive multiple sequence alignment with indel evolution*, BMC Bioinformatics 19:331. [DOI](https://doi.org/10.1186/s12859-018-2357-1); [full text](https://link.springer.com/article/10.1186/s12859-018-2357-1).
   - Equations (1)–(5): fixed-alignment marginal PIP likelihood and column pruning.
   - Equations (6)–(8): the three-move length-layer maximum recurrence, with a factor `||ν||/k` at every added column.
   - Discussion, p. 6: empirical single-maximum observation and proposed early stopping.
   - The paper's likelihood marginalizes ancestral substitution/indel histories **inside a fixed alignment**. The optimized length profile is a maximum over alignments at each length. Our result uses that same objective.

2. Bouchard-Côté and Jordan (2013), *Evolutionary inference via the Poisson indel process*, PNAS 110:1160–1166. [DOI](https://doi.org/10.1073/pnas.1220450110); [primary manuscript](https://www.stat.ubc.ca/~bouchard/pub/Bouchard2013Evolutionary.pdf); [supplement](https://www.stat.ubc.ca/~bouchard/pub/sup-Bouchard2013Evolutionary.pdf).
   - The general thinning identity is cited background. This package does not re-formalize Poisson random measures.
   - Our finite two-tip pruning identity explicitly includes root contributions and integrated branch insertions. It is not an arbitrary-score construction.

3. Maiolo et al. (2021), *ProPIP: a tool for progressive multiple sequence alignment with Poisson Indel Process*, BMC Bioinformatics 22:518. [DOI](https://doi.org/10.1186/s12859-021-04442-8); [full text](https://link.springer.com/article/10.1186/s12859-021-04442-8).
   - Checked for subsequent resolution. The described additions include stochastic backtracking and parallelization. No proof of length-profile unimodality or equivalent safe early termination was found in the inspected article.

## Exact interpretation

The strict profile `1/6,1/24,R/120,1/720` for `R>20` has a unique global maximum. It refutes unimodality and decline-based stopping. Calling it a counterexample to uniqueness of the global maximum would be incorrect.

All states and rates are positive and finite. The inputs use the fixed DNA alphabet. Terminal singleton columns are scored under the same evolutionary model, with no free-end convention. The model parameters are fixed during a merge, as in the original dynamic program.

## Current implementation inspection

The coordinating agent inspected ProPIP at commit
[`22502b22879688ac32e14273a5bc639d5c9a4f4e`](https://github.com/acg-team/ProPIP/tree/22502b22879688ac32e14273a5bc639d5c9a4f4e):

- [`src/FactoryPIPnodeRAM.cpp`](https://github.com/acg-team/ProPIP/blob/22502b22879688ac32e14273a5bc639d5c9a4f4e/src/FactoryPIPnodeRAM.cpp), blob `d1c5049b64b2aaff9411b36b80b4a29743078064`.
- [`src/FactoryPIPnodeCPU.cpp`](https://github.com/acg-team/ProPIP/blob/22502b22879688ac32e14273a5bc639d5c9a4f4e/src/FactoryPIPnodeCPU.cpp), blob `adfe0b68a34553a6f14f13d0066aab797ec07495`.

There is code with an `EARLY_STOP_THR` counter of 10, checked only at the completed endpoint. Two details prevent treating it as an active implementation of the conjectured decline rule: the compared current quantity is the incumbent maximum over completed lengths, hence nondecreasing; the predecessor variable also starts at negative infinity and is updated only inside a decrease branch. The inspected code therefore provides no basis for claiming that a current binary makes the erroneous stop. No executable was run and no upstream message or patch was sent. Our theorem concerns the proposed rule and any implementation that actually stops after a fixed number of declining endpoint layers.

## Novelty and exclusions

Targeted searches included `"Poisson indel" "unimodal"`, `"PIP" "alignment length" "unimodal"`, `"ProPIP" "early" "stop"`, and `"Poisson Indel" "early stopping"`, in addition to reading the primary articles. They did not reveal the exact profile theorem or the specific factorial-aware certificate. That is not a proof of priority.

The repository and prior PRs were screened before selecting this question; no prior attempt on `maiolo2018.1` was identified. Earlier alignment-windowing and GeoPIP packages were excluded. Selection details and parked older tracks are recorded in `docs/research-selection.md` and `docs/checkpoint.md`.

## Verification and formal boundary

A November 30, 2026 integration review rechecked the 2018 likelihood and dynamic-programming equations, its Discussion, and the 2021 follow-up. The package retains the original fixed-merge objective. Its 40 original targets passed the pinned build, the permitted-axiom audit and both Comparator kernels. No same-question duplicate was present in the repository catalogue.

## Formal boundary

The finite source proofs include the actual JC sum, column intensities, interior parameter realization, literal grid paths, matching reduction, all length optima, unbounded ratio, arbitrary patience, exact suffix maximum, and complete-frontier safety. General continuous-time Markov/Poisson constructions remain cited background. The Python implementation, floating-point diagnostic, rational machine-cost accounting, and external ProPIP C++ control flow are not formalized in Lean.

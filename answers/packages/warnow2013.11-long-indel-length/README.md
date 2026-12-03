# Root-sequence length bounds for tree reconstruction with long indels

This partial answer to [warnow2013.11](../../../questions/warnow2013.11.json) establishes finite sequence-length requirements for recovering an unrooted topology from a true alignment under state-independent overlapping block indels. It covers capped deletions and light-tailed unbounded deletions, including mixed-geometric deletion rates. A second-moment bound covers some heavier tails.

- [TeX manuscript](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Primary sources and prior-work audit](docs/SOURCES.md)
- [Finite generator, matching and coverage checks](checks/verify.py)
- [Lean draft](lean/LongIndelLength/Main.lean) and [Palomar metadata](lean/palomar/LongIndelLength/formalization.yaml)
- [Standalone Palomar source archive](palomar-long-indel-length.tar.gz)

The estimator uses LogDet distances on each pair's shared columns and the four-point rule. The estimated-alignment guarantee bounds the effect of an assumed matching error even when the alignment depends on the observed states. The draft does not bound the matching error of a general aligner.

The standalone Lean project pins Lean and Mathlib. Twelve theorem obligations remain unfinished. The continuous-time history construction, conditioning on true homology, Hoeffding estimates and drift-to-moment arguments still need formal bridges. Lean compilation and Comparator replay were deferred.

Tandy Warnow posed the question. The manuscript credits the original long-indel and likelihood-consistency results and the sources of the determinant estimator. The-Anh Vu-Le directed this contribution. OpenAI Codex with GPT-6.2 prepared the manuscript, executable checks and Lean draft.

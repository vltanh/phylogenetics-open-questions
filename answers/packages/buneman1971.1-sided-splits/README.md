# Compatible split scores between Buneman's index and ball clusters

This draft gives an explicit family for `buneman1971.1`. A parameter weights the two sides of an ordinary split differently while the input dissimilarity stays symmetric. Positive unordered splits remain compatible at every parameter. One endpoint recovers Buneman's construction and its four-point fixed points. The other endpoint uses strict ball clusters and has precisely the ultrametrics as fixed points. A second family fits the global diameter-and-gap definition of ball clusters. The intermediate construction can recover a split that the symmetric method misses on a weighted star.

The paper gives an algorithm using quartic arithmetic time and cubic space at a fixed parameter, and a perturbation bound for individual scores. Buneman's discussion leaves the original intermediate formulas unspecified. The family here supplies one construction with the stated endpoints. A local fixed-point characterization and empirical parameter choice for the intermediate cases remain open.

- [Paper in PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Sources and prior work](docs/sources.md)
- [Python verification](checks/verify.py), comparing incremental scores with exhaustive enumeration and checking reconstruction in 7,664 exact cases
- [Lean draft](lean/SidedSplits/Core.lean), with 16 unfinished proofs and no compilation claim. The project pins Lean 4 v4.37.0-rc1 and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
- [Standalone Palomar source](palomar-source.zip), including Challenge, Solution, Comparator, metadata, dependency pins, manuscript and checker. The Solution refers to the unfinished core.

Peter Buneman posed the question. N. Jardine, C. J. van Rijsbergen and C. J. Jardine introduced the ball-cluster approach. The-Anh Vu-Le directed the catalogue research. OpenAI Codex developed the construction and prepared the manuscript, checker and Lean draft.

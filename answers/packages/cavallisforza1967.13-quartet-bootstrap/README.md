# Topology-refitting bootstrap for the four-population additive tree

This package partially answers `cavallisforza1967.13` for the unrooted additive estimator on the authors' five published blood-group systems. It fits a nonnegative quartet anew in each of the 126 bootstrap count vectors. In 3068 of 3125 ordered draws the historically selected split is present. Its length has standard deviation 0.10103 with zero when absent and 0.09515 conditional on selection. Lengths and standard deviations use the source's distance units.

The empirical resampling law does not account for people sampled within populations. The uncertainty of the rooted modified-likelihood node times, ancestral positions and branch lengths remains open. The calculation reports separately what changes if a discrepant printed chord is retained.

- [Paper in PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Sources and historical comparison](docs/sources.md)
- [Python verification](checks/verify.py) and [results](checks/results.json). The verification certifies comparisons with integer intervals and recomputes the weighted moments.
- [Lean draft](lean/QuartetBootstrap/Core.lean), with eight unfinished theorem proofs. Lean compilation was deferred. The project pins Lean 4 v4.37.0-rc1 and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
- [Standalone Palomar source](palomar-source.zip), with Challenge, Solution, Comparator, metadata, dependencies, manuscript and checks. The solution wrappers refer to the unfinished core proofs.

Cavalli-Sforza and Edwards posed the question and supplied the example. The-Anh Vu-Le directed the catalogue research. OpenAI Codex derived and drafted the analysis and prepared the verification and draft formalization.

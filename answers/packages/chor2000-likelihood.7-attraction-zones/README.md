# Attraction zones above the likelihood barrier on the Chor quartet

This package advances [chor2000-likelihood.7](../../../questions/chor2000-likelihood.7.json). The original asks about zones of attraction after describing multiple-start hill climbing. Example B uses folded counts (14, 0, 0, 3, 0, 2, 1, 0) on topology 12|34. [Chor, Hendy, Holland and Penny, Table 1, Eq. (4), and p. 1540](https://doi.org/10.1093/oxfordjournals.molbev.a026252).

The highest possible minimum likelihood along a path between the two maximizing ridges is exactly 27/32 of maximum likelihood. The entire region strictly above it has two connected components, each a product of a convex four-dimensional set with an interval. Both complete update segments and successive points of sufficiently small-step projected-gradient ascent stay on their starting side. Every orbit from this region converges to a point of the corresponding ridge. A second update explicitly determines that point by preserving the relative allocation of pendant imbalance. Four strict rational tests extend the result to an open neighborhood within the four-pattern frequency simplex.

The all-state exact and semantic PR audit found no earlier package for this ID. Nearby work addresses different questions. [PR #979](https://github.com/vltanh/phylogenetics-open-questions/pull/979) certifies unique likelihood fits near an exact tree model for .6, and [PR #991](https://github.com/vltanh/phylogenetics-open-questions/pull/991) addresses full-support saturated ridges for .2. The outcome here is partial. It describes a fixed topology and specified optimizers in the whole strict high superlevel. Starts at or below the barrier, arbitrary full-support spectra and topology changes remain outside the result.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex).
- [Certificate and update functions](checks/attraction.py) and [independent parity and numerical chart checks](checks/verify.py). The regime checks and rational one-step test use exact arithmetic. The inverse chart implementation uses ordinary floating point.
- [Lean proof inventory](LEAN.md) and [standalone Palomar source archive](palomar-source.zip) with [SHA-256](palomar-source.zip.sha256).

Benny Chor, Michael D. Hendy, Barbara R. Holland and David Penny posed the question and gave example B. The-Anh Vu-Le directed the research. OpenAI Codex drafted the exact barrier, chart, iteration arguments, checks, and Lean statements.

# Identifying finite site-rate distributions on reversible star trees

**Question** [borges2020.3](../../../questions/borges2020.3.json) · **Scope** Partial.

A four-state reversible model with at most `K` positive site rates and an optional invariant atom is identifiable on stars with arbitrary positive pendant lengths from `4K+2` leaves, against all admissible star competitors. If the true pendant lengths are equal, `4K` leaves identify the entire model even when the competing tree has arbitrary topology. For equal input and equal pendants, `2K+1` leaves suffice, and two different models can agree on all patterns at `2K` leaves. The sharp lower bound allows arbitrary rate atom locations and weights.

[Manuscript PDF](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Standalone Palomar source](submission/palomar-source.zip)

## Exact question and earlier outcomes

Borges and Kosiol ask about GTR+Γ+I in the introduction, p. 1. This is their single-tree substitution example preceding their PoMo results. They cite prior work about continuous gamma rates but leave the binning convention and quantifier over parameters unspecified. The published theorem of Chai and Housworth identifies the unrooted topology, edge lengths, normalized reversible generator and rate mixture of mean-one continuous gamma plus an invariant atom. It uses at least two distinct nonzero eigenvalues and three distinct pair distances, or three distinct eigenvalues and two distinct distances. These conditions exclude all equal-distance stars, all single-decay equal-input generators, and other spectral and length exceptions. They do not cover discretized gamma distributions. [Borges and Kosiol](https://doi.org/10.1016/j.jtbi.2019.110074) · [Chai and Housworth, theorem and appendix](https://doi.org/10.1093/sysbio/syr023) · [Author preprint](https://elizabethhousworth.com/Papers/Identifiability.pdf)

The catalogue already has a full-quartet draft for continuous GTR+Γ+I with shared stationary composition, allowing repeated modes and stars. The finite-rate pairwise draft treats unknown discrete gamma category count and invariant fraction for almost every positive length vector at each fixed generator, with six leaves in general or four under stricter assumptions. We checked the catalogue, related packages and open and closed PRs by stable ID and terms for gamma rates, invariants and identifiability. The new result handles all star lengths under its stated hypotheses. [Continuous draft](../allman2008-gamma.1-f81-gamma-invariant) · [Generic discrete-rate draft](../allman2008-gamma.3-pairwise-rate-calibration/finite-rate-pairwise)

Recovering the finite physical law also recovers the conditional-mean Yang discretization's positive category count and invariant proportion. For two or more categories the smallest positive bin mean is strictly increasing with gamma shape. The one-bin model has no identifiable shape. Nongeneric discrete cases on non-star trees remain outside the draft. [Yang, pp. 307–308](https://doi.org/10.1007/BF00160154)

## Population inverse and checks

Even moments in a common pair eigenfunction recover Laplace values at sums of disjoint-pair lengths. Two prefix groups give a matrix pencil whose eigenvalues determine the transformed rate atoms, and whose normalized eigenvectors determine their weights. Equal pendant lengths give ordinary moments. Differencing adjacent moments removes the endpoint invariant atom from the Hankel pencil. Rate normalization and the inverse Laplace transform then recover the generator and distance scale from pair matrices.

Run `python checks/recover.py moments.json` with the NumPy version pinned in `checks/requirements.txt`. For arbitrary stars, the JSON contains `first` and `second` square numeric tables as in Theorem 1. For equal pendants, give a `moments` array of the population moments of orders 0 through `2K`. The code implements the finite rate-mixture step and uses floating-point tolerances. It reports the rate atoms after conditional mean normalization. The manuscript gives the subsequent spectral inversion for branch lengths and the generator.

Run `python checks/verify.py` to reproduce 87 exact prefix-moment and pencil-root checks, four arbitrary-star inversions, three equal-pendant inversions, and five exact equal-input collisions. The first two collisions were checked against all 272 four-state pattern probabilities. These checks do not give error guarantees for estimated moments.

## Draft formalization and credits

The five main declarations correspond to arbitrary-pendant recovery, equal-pendant recovery among all trees, equal-input upper and lower bounds, and strict increase of the first conditional-mean gamma bin. The Lean model integrates the rate-specific exponential transitions over a finite mass function, with the same stationary distribution at each rate. All five proofs remain unfinished. Lean, Comparator and kernel checks are deferred. The standalone archive pins Lean `v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

Rui Borges and Carolin Kosiol posed the catalogue question. Juanjuan Chai and Elizabeth A. Housworth proved the continuous-rate theorem. The-Anh Vu-Le directed the research. OpenAI Codex derived the population results and produced the manuscript, code, checks and Lean drafts.

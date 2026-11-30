## Partial answer to `shekhar2018.4`

The 2018 question asks for ASTRAL's data requirement after accounting for finite-sequence gene-tree inference. This directory supplies an explicit sufficient bound for MSC+CFN data, neighbor-joining gene inference, and exact ASTRAL quartet optimization.

When mutation rates are bounded above by less than `1/4` per coalescent time unit, with a positive lower bound and bounded species-tree height, the pipeline has sufficient total-data order `O(n^10 f^−4 log(n/δ))`. For fixed `n` this gives the proposed `f^−4` scaling. Rates may vary between branches and loci. A more general exponent gives a polynomial bound at every fixed finite upper CFN rate.

The main step jointly controls short gene edges and deep coalescence with independent integrated-hazard clocks. It does not assume unbiased gene-tree errors or independence between quartets within a locus. The polynomial dependence on `n` follows from an explicit telescoping exponential-moment bound.

### Prior work

The repository audit found no previous attempt at this question in the checked 308 refs / 286 PR snapshot. Nearby NJst, bipartition-cover and weighted-error questions were excluded. The manuscript credits the published fixed-length inconsistency of Roch–Nute–Warnow, METAL's direct-sequence analysis, Chan et al.'s quartet error exponents, and Zhang–Mirarab's MSC+Error results. It does not claim these as new. Details and search limits are in `NOVELTY-AUDIT.md`.

### Scope and validation

- **Partial:** general substitution models, ML gene inference, unequal population sizes, high-rate `f^−4` scaling, matching lower bounds, and heuristic ASTRAL search spaces remain open.
- Draft paper and PDF; source-reviewed Lean core; Challenge/Solution, comparator, audit, pinned dependencies and registry metadata follow the reference layout.
- The Lean probability/graph interfaces are explicit. The full stochastic pipeline is proved on paper and is not presented as an unconditional Lean theorem.
- Independent coupling, scalar-tail, exact categorical-margin, explicit-budget and source-package checks pass. Lean, NanoDa and Palomar compilation/validation were not run; no submission is claimed.

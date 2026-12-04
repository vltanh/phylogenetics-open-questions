# Pairwise mismatch covariance without a molecular clock

Each pair of mismatch distances needs at most four sampled taxa. A finite coalescent computation on their at most 15 lineage partitions gives the two covariance components for population-specific Jukes–Cantor rates. Within a locus, mutation at different sites is conditionally independent given the shared genealogy. The paper separates that shared-genealogy contribution from the additional finite-site contribution. It also gives the corresponding linear system for stationary finite-state substitution models, a delta covariance for the corrected concatenated distance, and the exact root-rate boundary for the expected within-locus delta coefficient. [Manuscript](docs/paper.pdf) · [Source](docs/paper.tex)

The finite-site covariance result conditions on the demographic tree and rates. The Jukes–Cantor concatenated correction uses the population mean and has a large-locus delta approximation. An unregularized per-locus inverse Jukes–Cantor estimator can be infinite at finite sequence lengths.

## Reproduction

From the package root, install the pinned NumPy and SciPy from `checks/requirements.txt`, then run `python checks/verify.py`. The calculation takes population assignments and rates for each demographic epoch and two root rates. It returns the pair list, mean vector, and both covariance matrices; the returned components are scaled by `1/m` and `1/(m K)` for `m` loci of length `K`. The reference implementation evaluates the Jukes–Cantor matrices in floating point. [Python implementation](checks/covariance.py) · [Cross-checks](checks/verify.py)

There are seven unfinished theorem proofs in `lean/NonclockCovariance/Main.lean`. The Lean draft covers the character identities, locus/site covariance, finite-epoch and ancestral equations, and conditional delta and last-root-wait formulas. The manuscript gives the general finite-state construction and genealogy integration proofs. Lean compilation and Comparator were deferred. The standalone archive pins Lean and Mathlib and bundles the manuscript, code, source audit, and Palomar targets. [Archive](submission/palomar-submission.tar.gz) · [SHA-256](submission/SHA256SUMS)

Georgios Aliatimis, Ruriko Yoshida, Burak Boyacı and James A. Grant framed the question. The-Anh Vu-Le directed the research. OpenAI Codex assisted with the derivations, proofs, synthetic checks and Lean draft.

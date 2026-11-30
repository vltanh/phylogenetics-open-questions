# Verification record

## Completed checks

- Twelve symbolic critical-prefix PGF moment checks, covering no immortal link and one immortal source.
- Eighty-seven exact finite block laws, checking the conditional covariance, fourth moment and product variance. These include fair binary contrasts and a five-value contrast with fourth moment five.
- One thousand seeded, finite, order-preserving birth-family descriptors checking both homology inclusions and retained-block interval separation. These are exact combinatorial checks, not a continuous-time simulation.
- Forty-eight exact rational parameter budgets, including all four risk terms, radius rounding, prefix safety and strict target accuracy.
- Three hundred seventy-five exact finite-law Chebyshev checks.
- Six literal finite Markov triple laws, forty-two independent-site block laws and nine retained-block tensor laws. The examples include stationary nonreversible kernels and a contrast with fourth moment five. The checks verify normalization, stationary marginals, the actual mixed moment, fourth moments, centered cross moments and the observed estimator variance.
- Ninety-six exact checks for full geometric history laws, including normalization/second-moment formulas, Chebyshev tails and conditional event mixtures. These use complete geometric-series formulas, not truncated histories.
- Forty-three independent Challenge/Solution signatures and canonical-definition copies synchronized to the production declarations.
- Production and Solution proof-token scan, official `formalization.yaml` v0.4 schema validation and pinned dependency validation.
- The revised eight-page manuscript was compiled twice after the final edit and every rendered page was visually reviewed. No clipping, overfull boxes or unresolved references were observed.

The research agent source-reviewed every proof module, including the finite-law construction, homology inclusions, moment arithmetic, conditional mixture, parameter budget and logarithmic conversion. The coordinating agent independently reviewed the complete mathematical draft and constants, then the new Markov/product construction, countable probability layer and full certificate wiring. A sibling agent reviewed the infinite-sum APIs. Source review used pinned Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, including `Fintype.prod_sum`, `instFintypeProd`, `Finset.prod_eq_zero`, `Summable.of_nonneg_of_le`, `Summable.tsum_finsetSum`, and the orientations of the sum-product and sum-order lemmas.

## Formal coverage boundary

The strongest target derives the root, endpoint and survival tails from convergent infinite-support moments. It derives conditional estimator bias and variance from actual finite Markov marking laws and deterministic survival sandwiches, without assuming output moments or independence between leaf pairs. The CTMC construction, its prefix-moment realization, and the explicit equality between its global observed-state projections and these marking laws remain unformalized. The published distorted-tree assembly theorem is also outside Lean. The exact correspondence and remaining bridges are in `COVERAGE.md`.

## Not performed

Lean elaboration or compilation, kernel replay, executable axiom audit, Comparator, NanoDa, external Palomar submission, independent human peer review and exhaustive novelty certification have not been performed. The proofs are **source-reviewed, uncompiled drafts**. Static scans and numerical checks do not substitute for kernel verification.

`lean/scripts/Audit.lean` is a future audit entry point. The comparator's permitted foundational axioms are a policy list, not a measured dependency report. The manuscript's full CTMC reconstruction theorem is not presented as an end-to-end formalized result.

## Reproduce

```sh
python checks/verify.py
python checks/states.py
python checks/source_check.py
python checks/package.py --check
```

The deterministic archive includes the sources, paper, metadata, checks and a per-file SHA-256 manifest. Its own SHA-256 is recorded separately in `submission.sha256`.

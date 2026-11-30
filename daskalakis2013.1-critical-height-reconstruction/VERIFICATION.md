# Verification record

## Completed checks

- Twelve symbolic critical-prefix PGF moment checks, covering no immortal link and one immortal source.
- Eighty-seven exact finite block laws, checking the conditional covariance, fourth moment and product variance. These include fair binary contrasts and a five-value contrast with fourth moment five.
- One thousand seeded, finite, order-preserving birth-family descriptors checking both homology inclusions and retained-block interval separation. These are exact combinatorial checks, not a continuous-time simulation.
- Forty-eight exact rational parameter budgets, including all four risk terms, radius rounding, prefix safety and strict target accuracy.
- Three hundred seventy-five exact finite-law Chebyshev checks.
- Twenty-seven independent Challenge/Solution signatures and canonical-definition copies synchronized to the production declarations.
- Production and Solution proof-token scan, official `formalization.yaml` v0.4 schema validation and pinned dependency validation.
- The seven-page manuscript was compiled twice after edits and every rendered page was visually reviewed. No clipping, overfull boxes or unresolved references were observed.

The research agent source-reviewed every proof module, including the finite-law construction, homology inclusions, moment arithmetic, conditional mixture, parameter budget and logarithmic conversion. The coordinating agent independently reviewed the complete mathematical draft and constants. Source review used the pinned Mathlib source at commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

## Formal coverage boundary

The finite proofs do not assume their final error bound: the strongest target derives the root, endpoint and survival tails from actual finite-law moments and combines these with conditional output moments. Its explicit conditional-mean and second-moment hypotheses are proved from the stochastic model in the manuscript. The CTMC construction and realization of the finite descriptor/state laws are not encoded in Lean. Nor is the published distorted-tree assembly theorem. The exact correspondence and remaining bridges are in `COVERAGE.md`.

## Not performed

Lean elaboration or compilation, kernel replay, executable axiom audit, Comparator, NanoDa, external Palomar submission, independent human peer review and exhaustive novelty certification have not been performed. The proofs are **source-reviewed, uncompiled drafts**. Static scans and numerical checks do not substitute for kernel verification.

`lean/scripts/Audit.lean` is a future audit entry point. The comparator's permitted foundational axioms are a policy list, not a measured dependency report. The manuscript's full CTMC reconstruction theorem is not presented as an end-to-end formalized result.

## Reproduce

```sh
python checks/verify.py
python checks/source_check.py
python checks/package.py --check
```

The deterministic archive includes the sources, paper, metadata, checks and a per-file SHA-256 manifest. Its own SHA-256 is recorded separately in `submission.sha256`.

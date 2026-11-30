# Status

**Original catalogue question: answered in the literature according to the original author's update.** Steel's July 2018 [conjecture list](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/conjectures_updated.pdf), page 5, marks SC1 solved and points to Susko (2008) in the May 2010 update. This package does not claim a new resolution of that question.

**Mathematical result: Claimed in the canonical three-taxon CFN tame-prior setting.** Exact joint weak-limit density, explicit global scalar inversion, arbitrary positive local prior weights, and a floating-point evaluator.

**Novelty: unconfirmed.** The inverse-Jacobian density is a proposed explicit-form refinement and the package provides partial formalization. Its precise overlap with Susko's full 2008 article remains to be checked; the article's abstract alone does not settle that comparison.

**Formal verification: source-reviewed, uncompiled partial mechanization.** The actual Gaussian kernel, scalar inverse, quotient derivatives and positive determinant are supplied as full proof scripts. The statistical limit and multivariate measure change of variables are outside the mechanization; see `THEOREM_MAP.md`.

## Completed

- Exact-ID/main-tree/PR/branch and primary-literature screen, including the final discovery of the author's solved-status update.
- Self-contained paper proof of the canonical likelihood-to-limit transition and density calculation.
- Actual-kernel analytic proof drafts plus independent Challenge/Solution targets.
- Symbolic score covariance and Jacobian checks, weighted inverse/derivative checks, independent kernel quadrature, density normalization and support moments.
- Pinned Lean/Mathlib source project; no compiler run requested.

## Remaining

- Independent specialist review of the asymptotic localization and a full-text comparison against Susko (2008) before claiming novelty for any refinement.
- Compile and repair elaboration/API issues; execute strict Comparator, kernel and axiom audits.
- Mechanize the explicitly listed statistical and measure-theoretic bridges.
- A certified interval implementation if certified numerical density values are needed.
- Further substitution models, nonclocklike truth, irregular or sample-size-dependent priors and priors charging the star are outside this result.

No external Palomar submission, merge, publication acceptance, or original-author endorsement is claimed.

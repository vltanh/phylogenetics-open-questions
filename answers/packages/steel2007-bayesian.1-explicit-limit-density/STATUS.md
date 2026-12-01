# Status

**Literature attribution.** Steel and Matsen asked for the joint density. Steel's later SC1 update marks the joint-or-marginal formulation solved and credits Susko (2008). Susko's accessible abstract describes four taxa. The scope of his three-taxon result awaits full-text review. [Steel and Matsen](https://matsen.fredhutch.org/papers/steel2007bayesian.pdf#page=3), [Steel's SC1 update](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/conjectures_updated.pdf#page=5), [Susko's abstract](https://academic.oup.com/sysbio/article-abstract/57/4/602/1631919)

**Result status: Claimed — complete mathematical answer under the original three-taxon clocklike CFN model and smooth positive priors.** Exact joint weak-limit density, explicit global scalar inversion, arbitrary positive local prior weights, and a floating-point evaluator.

**Novelty remains unconfirmed.** The inverse-Jacobian density is a proposed explicit-form refinement and the package provides partial formalization. Its precise overlap with Susko's full 2008 article remains to be checked; the article's abstract alone does not settle that comparison.

**Partial Lean coverage.** The pinned build, 21 target axiom audits, 190-declaration whole-library audit, and Comparator under Lean and NanoDa passed for the analytic core, including the Gaussian kernel, scalar inverse, quotient derivatives and positive determinant. The statistical limit and multivariate measure change of variables remain outside Lean. See `THEOREM_MAP.md`.

## Completed

- Exact-ID/main-tree/PR/branch and primary-literature screen, including the scope of the author's solved-status update.
- Self-contained paper proof of the canonical likelihood-to-limit transition and density calculation.
- Actual-kernel analytic proofs and independent Challenge/Solution targets.
- Symbolic score covariance and Jacobian checks, weighted inverse/derivative checks, independent kernel quadrature, density normalization and support moments.
- Pinned Lean/Mathlib build and 21-target axiom audit.

## Remaining

- Independent specialist review of the asymptotic localization and a full-text comparison against Susko (2008) before claiming novelty for any refinement.
- Mechanize the explicitly listed statistical and measure-theoretic bridges.
- A certified interval implementation if certified numerical density values are needed.

## Integration verification (1 December 2026)

The original source and manuscript use the same CFN likelihood, finite positive generating star branch, and fixed smooth priors positive at that star. The common-prior, equal-topology-weight specialization recovers the literal original question. The manuscript's localization/Laplace proof and global density transform give a complete mathematical answer; the unmechanized statistical bridge describes Lean coverage. This review has not verified a complete published joint-density answer, so the result is Claimed rather than Solved. See `checks/MODEL_REVIEW.md` and `checks/kernel-verification.json`.

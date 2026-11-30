# Coordinating review

Reviewed 2026-11-29 against the pinned Mathlib source at
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. This is mathematical and source
review, not Lean elaboration or kernel certification.

## Established result

**Status: Claimed.** The catalogue asks for a spatially correlated
Dirichlet-based BCA prior. The supplied hierarchical construction and exact
collapsed scoring answer that request. MCMC performance and consistency of
downstream species-tree estimators remain separate research questions.

For a proposed assignment of trees to ordered loci, the literal chronological
refresh-mask sum equals the coefficient-convolution calculation. This includes
the total refresh-count denominator, arbitrary interval persistence, asymmetric
Dirichlet masses and unvisited mass. The clade weights are nonnegative and
normalized whenever the assignment has positive probability. The algorithm
constructs the complete Beta mixture in quadratic arithmetic work.

The refresh kernel is established prior art. The proposed contribution is its
exact collapsed scoring algorithm for the BCA question, not a new stochastic
process or a polynomial algorithm for marginalizing every tree assignment.

The added spatial calculation preserves the one-location prior and gives
clade-indicator covariance `mu*(1-mu)*(1+A*R)/(A+1)`, where `R` is the product
of intervening copy probabilities and `A` is total concentration. At zero
persistence this reduces to the shared-Dirichlet covariance, and at unit
persistence it gives the Bernoulli variance. The derivation makes the
requested spatial dependence explicit rather than inferring it only from
the name of the prior.

## Review and corrections

The coordinator inspected the actual chronological-to-grouped bridge, the
full-count terminal product, coefficient nonnegativity, mixture normalization,
and the dense arithmetic-count recurrences. Early versions lacked some of
these bridges; they are now supplied by `Bridge.lean`, `Positive.lean`, and
`Cost.lean` rather than hidden assumptions about the final answer.

The optional mixture implementation initially recalculated a rising factorial
inside a double loop. It now precomputes denominator and column prefixes, so
the implementation follows the quadratic arithmetic argument. A missing
`noncomputable section` was corrected before regenerating the submission
statements. No proof-source admissions or custom axioms were found.

## Executed validation

- `python3 checks/verify.py`: **725 exact scenarios passed**, using literal
  chronological refresh masks independently of polynomial convolution.
- Covered evidence, normalization over all short tree sequences, posterior
  moments and refresh counts, zero/unit persistence, unvisited mass, and the
  kernel semigroup.
- `python3 checks/verify_spatial.py`: **9 exact covariance and stationarity
  scenarios passed**, independently enumerating chronological masks.
- `python3 lean/scripts/sync_targets.py --check`: **24 targets**, identical
  copied definitions and headers, and source admission scan passed.
- The five-page generated PDF was visually inspected. Submission metadata
  validates against the official v0.4 schema; archive contents and hashes
  are checked by `checks/package_submission.py --check`.

## Boundaries retained

Classical Dirichlet/Beta integral, conjugacy and aggregation formulas interpret
the finite algebra; they are not formalized continuous probability measures in
this package. The Python string-to-factor compiler, RAM/memory semantics, MCMC
mixing and species-tree consistency are outside the Lean targets. Exact rational
arithmetic can have growing bit complexity.

Lean compilation, kernel checking, runtime axiom inventory, Comparator and
NanoDa were not run. Intentional holes occur only in the independent Challenge.
No Palomar submission or human specialist review has occurred. The formal scope
and remaining scientific questions are recorded in `SCOPE.md` and the paper.

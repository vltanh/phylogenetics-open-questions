# Verification record

Date: 2026-11-29. Status: **source-reviewed, uncompiled Lean draft**.

## Mathematical review

The coordinating agent independently reviewed the finite expectation/inclusion proofs, the all-budget Bernoulli impossibility argument, the conditioning identities, and the paper's formal boundary. The general sampling correction is attributed to Horvitz–Thompson. The all-budget argument uses a direct recurrence and induction, with the n=2 boundary established by expansion.

Relevant API declarations were inspected in pinned Mathlib source: `Fintype.prod_sum`, `Finset.sum_ite_eq'`, `Finset.prod_eq_zero`, `pow_lt_pow_left₀`, and `pow_lt_one₀`. Source review is not Lean elaboration or kernel validation.

## Executed checks

`python checks/verify.py` independently enumerates draw vectors before collapsing them to sets:

- 300 exact stratified designs;
- 900 inclusion-probability identities;
- 2,400 event-expectation identities;
- 13 two-draw Bernoulli parameters;
- 140 arbitrary-budget drift cases;
- source-observable pair preservation on a literal three-row MSA;
- duplicate invariance, uncovered target rejection, and estimator range witnesses.

`checks/audit.py` checks declaration/header correspondence, proof-source replay, no admissions or new axioms outside Challenge, dependency pinning, and metadata. `checks/package.py` creates a deterministic archive and verifies every member against its source and payload hash.

The paper was rendered with LaTeX and all six page images were visually inspected. No clipped equations, overlapping text, or missing symbols were observed.

## Not executed or claimed

Lean compilation, kernel checking, runtime axiom enumeration, Comparator, NanoDa, upstream PSAR integration, HMM posterior verification, empirical accuracy benchmarking, external submission, independent human review, and exhaustive novelty certification.

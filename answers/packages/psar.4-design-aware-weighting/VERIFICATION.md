# Verification record

The mathematical source review is dated 2026-11-29.

**AI reviewed and Lean verified.** The pinned Lake build passes. The transitive axiom audit of the library and Solution found no dependencies outside `propext`, `Classical.choice` and `Quot.sound`. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

## Mathematical review

Testing one alignment indicator at a time forces inclusion probability times weight to equal the prescribed target mass. Independence gives the exclusion probability by multiplication. The estimator follows the Horvitz–Thompson principle. The Bernoulli support argument expands the two-draw boundary and uses a recurrence and induction for budgets of at least three. The conditioning identities separate contexts that can change a residue pair from those that preserve it.

Relevant API declarations were inspected in pinned Mathlib source: `Fintype.prod_sum`, `Finset.sum_ite_eq'`, `Finset.prod_eq_zero`, `pow_lt_pow_left₀`, and `pow_lt_one₀`.

## Executed checks

`python checks/verify.py` enumerates draw vectors before collapsing them to sets. It checks exact stratified inclusion and event expectations, the two-draw Bernoulli boundary and drift under larger budgets. The fixtures test pair preservation on a three-row alignment, invariance under duplication, rejection of an uncovered target and violations of the unit interval by unbiased scores.

`checks/audit.py` checks declaration/header correspondence, proof-source replay, no admissions or new axioms outside Challenge, dependency pinning, and metadata. `checks/package.py` creates a deterministic archive and verifies every member against its source and payload hash.

## Scope

The formal results concern finite probability tables. Recovering probabilities from the upstream HMM and testing biological accuracy are separate tasks.

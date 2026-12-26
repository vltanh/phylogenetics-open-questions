# Verification record

Status **Claimed**. November 30, 2026 verification.

## Mathematical and computational checks performed

1. Full primary-source audit of the profile score, literal `S/M` recurrence, terminal gaps, average linkage, and stopping rule.
2. Independent exhaustive matched-cell-path enumeration of the robust witness: **4,531 paths**, **4,539 strict linear comparisons**, exact minimum parameter radius **4/5**. The enumerator chooses increasing index subsequences and does not use the search or dynamic-programming implementation.
3. Separate `S/M` recurrence reconstruction of the robust witness, with exact rational profile scores and conventional projected gap-run scores.
4. Independent uniform-witness enumeration: **6,612 paths**, **6,625 strict comparisons**; exact initialization followed by transient length one and period two. Separate recurrence reproduction agrees.
5. Source-level audit of **21** independent Challenge/Solution target statements, verbatim shared definitions, Challenge imports, dependency pins, and no admission or new-axiom commands in library/Solution sources.
6. v0.4 metadata checked against the official schema, retrieved as blob `19f4a46a1bc0e4798dca7bcb7ed57281b1c8c996`.
7. The updated manuscript PDF was rebuilt with Tectonic and checked for clipping. Its numbered statements and mathematical certificate tables have corresponding Lean targets.
8. Deterministic archive checked byte-for-byte against its source files and SHA-256 manifest.

The coordinating agent independently rederived both numerical witnesses; another agent reviewed mathematical and formal-source correspondence. These are AI reviews, not human peer review.

## Lean verification

All 21 target statements passed the pinned Lean build and enforcing audit. Only
`propext`, `Quot.sound` and `Classical.choice` occur as axioms. The kernel checks
finite comparisons separately for each merge and initial pair, using Boolean
list tests and their membership lemmas. The sandboxed Comparator accepted
all 21 statements with Lean's default kernel from independent module exports.
The temporary local configuration disables NanoDa. The tracked configuration
enables NanoDa for downstream verification. The package has no external
Palomar submission or acceptance.

## Scope

Lean takes the finite legal matched-cell language as its algorithm definition. General equivalence with the optimized `S/M` implementation is not a separate kernel theorem; both witnesses are independently reproduced by that recurrence. The proofs concern the stated finite legal-path model of Corpet's published recurrence, with full profile-size denominators, free terminal gaps, and separate internal projected gap runs. All witness projected scores agree with the source matched-path convention. The input score matrices satisfy the source's nonnegativity requirement strictly. Exact pairwise initialization is stated separately from the source's FASTP implementation. Four-row examples refute universal convergence; no minimum row count or absence of every possible fixed point is asserted.

# Manual review record

Status: mathematical and Lean-source review completed; Lean was not compiled. This record does not establish kernel verification.

## Mathematical review

- Checked the Yule construction against actual uniform selection among the leaves, including multiplicities when two choices give the same plane shape. The three one-step moment identities imply the stated variance increment, and the normalized central-binomial recurrence telescopes to the formula in Theorem 1.
- Checked the distinction between the uniform law on labelled unordered trees and the uniform law on unlabelled unordered shapes. The independent PDA split kernel agrees with the Catalan plane-tree kernel. The Lean development proves this algebraic identity and equality of the finite laws; it also proves invariance of the statistic under child exchanges.
- Checked the first and second moment power-series equations by expanding the fork statistic before taking sums. Independently verified the two polynomial identities used to reduce the second moment; both symbolic residuals are zero.
- Checked the coefficient extraction, the shift from `m` internal vertices in Lean to `n=m+1` leaves in the paper, and the scalar variance recurrence. All numbered paper results have matching declarations.
- Reviewed the novelty boundary: the 2021 source already gives a finite weighted Yule sum. The draft credits it and claims the simpler closed form/direct derivation, together with the explicit finite PDA formula and recurrence.

## Reproducible checks performed

`python checks/verify.py` passed for the two source-model moment recurrences through 120 leaves, all 6,918 plane trees through ten leaves, and direct Yule growth through nine leaves. Statistics on enumerated trees are computed independently from leaf depths.

The Challenge/Solution target signatures and shared definitions match. The v0.4 metadata passes schema validation. Static source inspection finds no proof holes or additional axioms in the library or Solution. The 14 intentional Challenge holes are the obligations to be checked by Palomar. Dependency versions are pinned consistently.

Non-obvious Mathlib names were inspected in the pinned source, including list enumeration, finite sums, factorial and Catalan identities, and formal-power-series coefficients. This inspection cannot replace elaboration. The paper was rendered and all six pages visually reviewed; equations, tables, and references are legible and unclipped.

## Remaining validation

Run Lean elaboration, the transitive axiom audit, and Comparator before representing the package as kernel-verified. Independent review of novelty and mathematical presentation remains appropriate for a research draft. No Palomar submission was made.

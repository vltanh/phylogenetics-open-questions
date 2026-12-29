# Verification record

## Completed

- Derived the finite probability law, actual coordinate marginals, and Shannon
  information formulas directly; reviewed the finite and asymptotic arguments.
- Inspected relevant Mathlib definitions and theorem signatures at revision
  `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
- Ran `checks/verify.py`: 87,376 exact lattice-pair inequalities and 28 exact
  coordinate-marginal tables passed for one through seven observations.
- Verified the strict four-bit sign by the exact integer comparison
  `3^51 > 2^46 * 5^15`. Decimal calculations independently cross-check the
  information formulas; they are not used to establish the sign.
- Checked identical shared definitions, six identical Challenge/Solution
  signatures, and absence of proof placeholders or added axioms outside the
  independent Challenge. Its six placeholders are intentional.
- Validated `formalization.yaml` against the official v0.4 JSON schema.
- Built the five-page PDF from `docs/paper.tex` twice and visually inspected all
  pages. No clipped content, overflowing tables, or unresolved references were
  observed. Build logs contain no overfull-box or undefined-reference warnings.

Machine-readable finite and source checks are in `audit/check-results.json`.
The search records are in `audit/literature.md` and `audit/repository.json`.

## Not performed

Lean compilation, kernel checking, axiom-output validation, and Comparator
execution were not performed. Consequently this is a **source-reviewed,
uncompiled Lean draft**, not a verified formalization. Source review can miss
elaboration or tactic failures. The standard axiom list in the metadata is an
expected dependency set rather than observed kernel output.

No human review and no Palomar submission are claimed. The cited FKG implication
is background interpretation and is outside the formalized claims.

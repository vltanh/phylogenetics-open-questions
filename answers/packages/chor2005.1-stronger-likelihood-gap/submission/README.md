# Palomar submission packet

**Status: prepared, not submitted.** The mathematical result is marked
**Claimed**. The pinned Lean build and axiom audit passed for the 13 formal targets.

Run `python3 submission/package.py` from the question directory to create the
deterministic `palomar.zip` and its SHA-256 manifest. The bundle includes the
paper, source audit, question-selection audit, exact checks, pinned Lean
project, independent Challenge and Solution, comparator configuration,
formalization metadata, and axiom-audit script.

The 13 Palomar targets cover the new numbered arithmetic and analytic results
in the paper. The metadata explicitly excludes formalization of the cited
graph/PCP/asymptotic reduction theorems. The placeholder proofs occur only in
the Challenge; Solution and the proof library contain complete draft proofs.

Before accepting a formal-proof claim, the submission environment should run
`lake build`, `lake env lean scripts/Audit.lean`, and its Comparator/NanoDa
pipeline. Comparator and NanoDa replay remain pending. The
comparator configuration permits only `propext`, `Quot.sound`, and
`Classical.choice`. It does not grant permission to insert new axioms.

The manuscript's headline hardness constants are literature consequences.
Metadata and submission descriptions must preserve that attribution and must
distinguish the modified likelihood from ordinary negative log likelihood.

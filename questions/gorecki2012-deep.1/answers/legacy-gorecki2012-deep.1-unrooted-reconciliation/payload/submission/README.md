# Palomar review package

The submission files follow the reference layout under
`lean/palomar/UnrootedMDC/`:

- `Challenge.lean`: seven independent theorem statements, with submission holes.
- `Solution.lean`: explicit forwarding to the checked proof library.
- `comparator.json`: all seven targets, standard Lean axioms only, Nanoda enabled.
- `formalization.yaml`: v0.4 provenance, scope, fidelity, and alignment metadata.

The canonical shared contract is in theorem-free `UnrootedMDC/Defs.lean` and
`UnrootedMDC/SegmentDefs.lean`. No proof module is imported by the Challenge.
`lean/scripts/sync_challenge_defs.py --check` validates that import closure.

The mathematical deliverable is `docs/paper.pdf`, generated from `docs/paper.tex`.
Every numbered theorem has a corresponding comparator target. The separate
`docs/implementation.md` explains the Python prototype's formal boundary and
the remaining linear-time question.

Build and audit with the commands in the root README. Local compilation and the
442-declaration axiom audit passed. The repository CI performs the independent
comparator/Nanoda check; its actual run status should be consulted before
submission. Do not infer comparator success merely from local Lean compilation.

This is a prepared review package. It has not been submitted to Palomar or
accepted. Authorship metadata and mathematical scope remain subject to maintainer
review; no human proof review or original-author endorsement is claimed.

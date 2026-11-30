# Verification record

## Completed checks

- Five symbolic identities from direct differentiation of the explicit PGF and its backward ODE.
- 1,620 exact rational binary inverse cases, including both silent endpoints.
- Five additional alphabet and boundary profiles, with up to four symbols.
- 84 exact evaluations of the full no-insertion PGF collision, including empty roots.
- Four invalid exact-moment inputs rejected by the reference inverse.
- Independent generator calculation: 21 cases, using the original birth, death and reset transition rules rather than the PGF formula. The cases include one through four symbols, subcritical/critical/supercritical lengths, zero substitution, zero reset coordinates, informative point-mass boundaries and silent models.
- Canonical-definition and 29-target signature synchronization; no substantive source proof holes or custom axioms.
- Official `formalization.yaml` v0.4 schema and pinned dependency validation.
- The paper was compiled; all five rendered pages were visually reviewed, with no clipping or overflow observed.

The research agent reviewed every proof module; the coordinating agent independently checked the PGF, inverse and original generator. The deterministic archive and per-file manifest were regenerated after the final source and PDF review.

## Not performed

Lean compilation/elaboration, kernel replay, compiled dependency/axiom audit, Palomar Comparator or NanoDa validation, external Palomar submission, independent human peer review and exhaustive publication-priority review were not performed. The recorded source checks do not substitute for any of these.

`lean/scripts/Audit.lean` is a future strict axiom gate, not a receipt of a completed run. `comparator.json` lists permitted foundational axioms; it is not a measured proof-dependency report.

## Reproduction

The commands are in `README.md`. The Python checks are supplementary evidence and cannot prove the unrestricted theorem. The manuscript supplies the mathematical proof, and the matching Lean files are complete uncompiled proof drafts.

## Concrete definition protection

`lean/palomar/TkfComposition/definitions.json` records every explicit canonical
definition, the `Jet` structure and its constructor/projections, and the SHA-256
of the copied source. The generator and source checker enforce this inventory.
The comparator's `definition_names` list is intentionally empty: that option
identifies definitions whose bodies are left unspecified, not ordinary model
definitions. Concrete dependencies are compared transitively through the target
theorems. See the [official Lake documentation](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/).

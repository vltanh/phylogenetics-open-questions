# Submission package — Partial result

This package follows the repository reference layout `fischer2025-perfect.3-fixing-taxon-extremum`: manuscript, pinned Lean project, independent Challenge/Solution, Comparator metadata, checks, and a deterministic archive.

**Question-level status: Partial.** Submit the finite rigid-core reconstruction criterion, its decoration class, and the exact finite pairing/probability results. Do not describe this package as a resolution of the almost-all network question. The candidate asymptotic argument and missing ensemble identifications are recorded separately.

## Entry points

| Item | Path |
|---|---|
| Paper | `docs/paper.pdf` |
| Paper source | `docs/paper.tex` |
| Lean library | `lean/TwoCard/Main.lean` |
| Challenge | `lean/palomar/RigidCoreTwoCards/Challenge.lean` |
| Solution | `lean/palomar/RigidCoreTwoCards/Solution.lean` |
| Formalization metadata | `lean/palomar/RigidCoreTwoCards/formalization.yaml` |
| Comparator configuration | `lean/palomar/RigidCoreTwoCards/comparator.json` |
| Archive | `submission.zip` |

The Challenge imports only Mathlib. Primitive graph, pairing, and probability definitions are independent exact copies. Canonical-edge coordinate definitions carry their well-formedness helper proofs. Reconstruction, counting, and probability target proofs are absent from the Challenge. The Solution imports the completed draft library and supplies the same 22 theorem signatures exactly.

Targets use primitive-model bijection and cardinality statements. They do not replace the constructed suppression map by an assumed correct chart. The library additionally defines that actual map and proves its exact fibres; its proof-bearing construction chain is intentionally not restated as an independent Challenge premise.

## Validation status

- Mathematical and source review: performed by collaborating agents, with scope checks and independent exact enumeration.
- Source synchronization and absence of library/Solution `sorry`, `admit`, or added `axiom`: checked by the supplied scripts.
- Lean elaboration, compilation, kernel checking, executed axiom audit, and Comparator: **not run**.
- Palomar service submission or acceptance: **not performed**.

The package is prepared for submission/review; it is not certified as accepted or kernel-checked. The user requested a draft proof without a compilation requirement.

## Reproducibility

```sh
python3 checks/verify.py
python3 lean/scripts/sync_package.py --check
python3 lean/scripts/check_package.py
python3 checks/build_submission.py --check
```

From `lean/`, a later reviewer may run the pinned project with `lake build` and the audit script with `lake env lean scripts/Audit.lean`. These are instructions for unperformed validation, not a report of successful execution.

The archive builder uses a fixed timestamp, sorted members, fixed file mode, stored ZIP entries, and a SHA-256 manifest. It includes all selected source/documents and excludes caches and its own prior archive. `submission.zip.sha256` covers the complete ZIP.

## Precise scope boundary

The lower-bound generator theorem constructs a nonisomorphic **simple graph** on the exact same vertex set with the same raw card. Network-class membership is a prose interpretation for suitable cubic bases, not a formal endpoint. The asymptotic note is not a numbered theorem in the submitted paper. No literature result or guessed reconstruction/model statement is added as a Lean axiom.

The intended public PR label is **Partial**. If a matching label is unavailable, the PR title and body must state this status explicitly.

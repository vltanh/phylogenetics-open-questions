# Palomar package

**Prepared for review/submission; not submitted.** The Lean sources are
complete drafts, source-reviewed and uncompiled. This package follows
`fischer2025-perfect.3-fixing-taxon-extremum` while explicitly recording that
kernel, Comparator, and NanoDa validation have not run.

## Contents

- `docs/paper.pdf`, `docs/paper.tex`: manuscript with the formal boundary.
- `lean/AllRoot/`: reusable definitions and source proofs.
- `lean/palomar/AllRoot/Challenge.lean`: independent definitions and target
  theorem statements with intentional proof holes; imports only Mathlib.
- `lean/palomar/AllRoot/Solution.lean`: independent definitions and complete
  proofs in the same namespace; does not import the Challenge.
- `lean/palomar/AllRoot/comparator.json`: exact target names, permitted
  standard axioms, and requested NanoDa setting.
- `lean/palomar/AllRoot/formalization.yaml`: v0.4 metadata with the explicit
  uncompiled review status and source prerequisites.
- `lean/scripts/Audit.lean`: future axiom-audit commands; not executed.
- `submission/palomar-source.zip` and `SHA256SUMS`: deterministic source
  package and integrity record.

The two modules deliberately redeclare the same namespace in separate
compilation units. They must not be imported together. Target statements
and definitions are generated from the same reviewed source and checked
for exact textual equality. Solution helper proofs are included in full.

## Intended verification commands

These commands are provided for a later compilation/review environment;
they have **not** been run in this task:

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

Then run the receiving Palomar service's Comparator and NanoDa workflow
with `palomar/AllRoot/comparator.json`. A JSON `enable_nanoda: true` setting
requests that step; it is not evidence that it has happened.

`regular_joint_optimality` proves the new shared-switching transfer with
the published rooted lower-bound and per-gene certificate as explicit
hypotheses. The Challenge does not assume the conclusion, the all-root
message identity, or the existence of a common optimum. The old rooted
graph/scenario correspondence is credited and outside the formal scope.

Before submitting as kernel-verified, compile the pinned project, address
any elaboration issues, run the audit/comparator checks, and update
verification metadata to reflect the actual results. No credentials,
external submission, or author endorsement is needed to inspect this draft.

# Local verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

## Entry points

- Project path in the repository: `answers/packages/truszkowski2015.1-gtr-gap-consistency/lean`.
- Independent challenge: `palomar/GTRGaps/Challenge.lean` (imports only Mathlib).
- Supplied solution: `palomar/GTRGaps/Solution.lean`.
- Comparator configuration: `palomar/GTRGaps/comparator.json`.
- Registry metadata: `palomar/GTRGaps/formalization.yaml`.
- The vendored `formalization.schema.json` is the official v0.4 schema, retrieved
  from `mathlib-initiative/formalization.yaml`.
- Paper: `docs/paper.pdf` and `docs/paper.tex`.
- Source-to-paper scope and background boundaries: `COVERAGE.md`.

## Checks available without compiling Lean

Run these checks from the package directory.

```sh
python checks/verify.py
python lean/scripts/sync_submission.py --check
python checks/verify_package.py
python checks/build_bundle.py
sha256sum -c submission.sha256
```

The numerical/exact checker tests independent finite instances. The package checker
validates metadata, pins, copied target headers and absence of admissions in the
proof development. These checks do not establish that Lean elaborates the scripts.
The archive builder checks every archived byte against the manifest and local source.
Dependencies for the package checker: Python 3.11+, PyYAML and jsonschema.
See the checker file or README for its mathematical-check dependencies.

## Formal checks

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/GTRGaps/comparator.json
```

The library and Solution use only propositional extensionality, classical choice and quotient soundness.

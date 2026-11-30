# Palomar submission package

This directory follows the `fischer2025-perfect.3-fixing-taxon-extremum` layout: draft paper, pinned Lean project, independent statement/solution files, Comparator configuration, metadata, audit source, checks and a complete deterministic archive.

## Submission contents

- `docs/paper.pdf` and `docs/paper.tex`: the complete seven-page draft.
- `lean/palomar/SplitCollapse/Challenge.lean`: independent Mathlib-only definitions and 36 target statements with intentional placeholders.
- `lean/palomar/SplitCollapse/Solution.lean`: independent Mathlib-only definitions and complete proofs, with no `sorry`, `admit`, added axioms, unsafe definitions or `native_decide`.
- `lean/palomar/SplitCollapse/comparator.json`: the exact 36 theorem targets and standard permitted axioms; NanoDa is configured but has not run.
- `lean/palomar/SplitCollapse/formalization.yaml`: official v0.4 metadata with question scope, sources, model provenance, explicit formal boundary and review status.
- `lean/palomar/SplitCollapse/formalization.schema.json` and `v0.4.schema.json`: copied official schemas, included for offline metadata validation.
- `lean/scripts/Audit.lean`: a future axiom-audit command that imports only the standalone Solution.
- `lean/SplitCollapse/`: the canonical modular proof sources.
- `lean/lean-toolchain`, `lean/lakefile.toml`, `lean/lake-manifest.json`: pinned dependencies.
- `checks/`: exact diagnostic, independent verification, literal-source audit and deterministic packager.
- `LICENSE`: the parent repository’s Apache-2.0 license.

## Recreate and inspect without compiling Lean

Use Python 3.11 or later. `checks/requirements.txt` pins NumPy (the numerical SVD checker), PyYAML and jsonschema (metadata audit). The diagnostic and archive audit use only the standard library.

From this directory:

```sh
python -B checks/verify.py
python -B lean/scripts/sync_submission.py
python -B checks/source_audit.py
python -B checks/package.py
python -B checks/archive_audit.py
```

When canonical sources intentionally change, first regenerate the snapshots with:

```sh
python -B lean/scripts/sync_submission.py --write
```

The archive contains one top-level question directory and a SHA-256 manifest. The archive itself is excluded from that manifest to avoid recursive hashing. File bytes and manifest entries must be checked again after any edit.

## Status for submission

The complete package is prepared for review and later Palomar ingestion. No upload or external submission has occurred. **Lean compilation was deliberately not performed.** The target proofs have been source-reviewed and independently checked mathematically/computationally; this does not establish kernel acceptance. Comparator and NanoDa were not run.

Only standard foundational axioms (`propext`, `Quot.sound`, `Classical.choice`) are permitted by the configuration. The audit source is supplied for an authorized later verification run. Challenge placeholders should never be imported as completed results.

The full score distribution remains open. The submission claims the exact collision certificate, the weighted common spectrum and bootstrap persistence, the actual JC common atom and restricted-observation lower bound, and the explicitly stated positive-family central-split recovery calculation. Refer to `docs/SCOPE.md` for the precise model and formalization boundary.

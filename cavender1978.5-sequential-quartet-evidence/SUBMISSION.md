# Submission entry point

This archive follows the repository's `fischer2025-perfect.3-fixing-taxon-extremum` layout.
It contains the manuscript, proof draft, independent challenge and solution, pinned dependency
manifest, strict comparator configuration, metadata, and reproducible checks.

| Field | Value |
|---|---|
| Catalogue question | `cavender1978.5` |
| Repository project path | `cavender1978.5-sequential-quartet-evidence/lean` |
| Project path after extracting `submission.zip` | `lean` |
| Challenge | `QuartetEvidence.Challenge` |
| Solution | `QuartetEvidence.Solution` |
| Comparator configuration | `lean/palomar/QuartetEvidence/comparator.json` |
| Registry metadata | `lean/palomar/QuartetEvidence/formalization.yaml` |
| Independent target count | 30 |
| Toolchain | `leanprover/lean4:v4.37.0-rc1` |
| Mathlib commit | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |

## Checks performed

Mathematical and Lean source review, exact arithmetic checks, copied-definition and theorem-signature
synchronization, official v0.4 metadata validation, and visual inspection of all 7 PDF pages.
`docs/review.md` records the scope. No Lean compilation, kernel audit, Comparator/NanoDa run,
human review, or external Palomar submission is claimed.

From this question directory:

```sh
python -m pip install -r checks/requirements.txt
python checks/verify.py
python lean/scripts/check_package.py
python checks/audit_package.py
python checks/build_submission.py
sha256sum -c MANIFEST.sha256
sha256sum -c submission.zip.sha256
```

The two SHA-256 files authenticate the payload and the archive. The deterministic archive excludes
LaTeX auxiliary files, caches and itself. Its payload paths are relative to this question directory.

## Optional elaboration and submission validation

These commands follow the reference project and have **not** been run in this work:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/QuartetEvidence/comparator.json
```

Comparator requires the supported sandbox environment (including `bubblewrap`). Its configuration
permits only `propext`, `Quot.sound` and `Classical.choice`, and keeps independent NanoDa checking
enabled. The intended Challenge proof holes are separate from the complete Solution source.

## Rebuild the manuscript

```sh
cd docs
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

Regenerate `submission.zip` and both manifests after any source or PDF change.

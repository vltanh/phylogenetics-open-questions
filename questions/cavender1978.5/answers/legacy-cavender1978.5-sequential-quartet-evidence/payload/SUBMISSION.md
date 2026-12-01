# Submission entry point

This archive follows the repository's `fischer2025-perfect.3-fixing-taxon-extremum` layout.
It contains the manuscript, Lean proofs, independent Challenge and Solution, pinned dependency
manifest, strict comparator configuration, metadata, and reproducible checks.

| Field | Value |
|---|---|
| Catalogue question | `cavender1978.5` |
| Repository project path | `drafts/cavender1978.5-sequential-quartet-evidence/lean` |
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
`docs/review.md` records the scope. The pinned Lean build and local axiom audit passed for all 30 targets. Comparator and NanoDa validation are pending.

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

## Reproduce the pinned Lean build and local axiom audit

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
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

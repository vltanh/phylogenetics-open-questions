# Submission entry point

This archive follows the repository's `fischer2025-perfect.3-fixing-taxon-extremum` layout.
It contains the manuscript, Lean proofs, independent challenge and solution, pinned dependency
manifest, strict comparator configuration, metadata, and reproducible checks.

| Field | Value |
|---|---|
| Catalogue question | `veraruiz2014.1` |
| Repository project path | `drafts/veraruiz2014.1-exact-recoding/lean` |
| Project path after extracting `submission.zip` | `lean` |
| Challenge | `Recoding.Challenge` |
| Solution | `Recoding.Solution` |
| Comparator configuration | `lean/palomar/Recoding/comparator.json` |
| Registry metadata | `lean/palomar/Recoding/formalization.yaml` |
| Independent target count | 5 |
| Toolchain | `leanprover/lean4:v4.37.0-rc1` |
| Mathlib commit | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |

## Checks performed

Mathematical and Lean source review, exact arithmetic checks, copied-definition and theorem-signature
synchronization, official v0.4 metadata validation, and visual inspection of the PDF.
The pinned Lean build, axiom audit, and Comparator with both kernels passed.
`docs/review.md` records the exact scope and checks.

From this question directory:

```sh
python -m pip install -r checks/requirements.txt
python checks/verify.py
python lean/scripts/sync_challenge_defs.py --check
python checks/audit_package.py
python checks/build_submission.py
sha256sum -c MANIFEST.sha256
sha256sum -c submission.zip.sha256
```

The two SHA-256 files record the checksums of the payload and the archive. The deterministic archive excludes
LaTeX auxiliary files, caches and itself. Its payload paths are relative to this question directory.

## Pinned Lean verification

Run these commands from this question directory after installing the pinned dependencies:

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
export PATH="$(lean --print-prefix)/bin:$PATH"
lake env lake comparator --config=palomar/Recoding/comparator.json
```

Comparator requires the supported sandbox environment (including `bubblewrap`). Its configuration
permits only `propext`, `Quot.sound` and `Classical.choice`, and keeps independent NanoDa checking
enabled. The five deliberate Challenge placeholders are separate from the complete Solution source.

## Rebuild the manuscript

```sh
cd docs
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

Regenerate `submission.zip` and both manifests after any source or PDF change.

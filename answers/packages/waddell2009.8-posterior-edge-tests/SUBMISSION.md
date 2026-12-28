# Submission entry point

This archive follows the repository's `fischer2025-perfect.3-fixing-taxon-extremum` layout.
It contains the manuscript, proof draft, independent challenge and solution, pinned dependency
manifest, strict comparator configuration, metadata, and reproducible checks.

| Field | Value |
|---|---|
| Catalogue question | `waddell2009.8` |
| Repository project path | `waddell2009.8-posterior-edge-tests/lean` |
| Project path after extracting `submission.zip` | `lean` |
| Challenge | `PosteriorEdge.Challenge` |
| Solution | `PosteriorEdge.Solution` |
| Comparator configuration | `lean/palomar/PosteriorEdge/comparator.json` |
| Registry metadata | `lean/palomar/PosteriorEdge/formalization.yaml` |
| Independent target count | 27 |
| Toolchain | `leanprover/lean4:v4.37.0-rc1` |
| Mathlib commit | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |

## Checks performed

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

From this question directory:

```sh
python -m pip install -r checks/requirements.txt
python checks/verify.py
python lean/scripts/sync_submission.py --check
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
lake env lake comparator --config=palomar/PosteriorEdge/comparator.json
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

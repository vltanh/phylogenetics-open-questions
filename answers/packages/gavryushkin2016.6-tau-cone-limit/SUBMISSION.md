# Palomar submission package

**Question:** `gavryushkin2016.6`. **Catalogue status:** Partial. **New result:** Claimed τ-space limit theorem, with an O(1/n) failure bound for the original uniform cubes. **Current proof status:** mathematical and source review only; Lean compilation is deliberately pending.

The directory follows the reference `fischer2025-perfect.3-fixing-taxon-extremum` layout. `submission.zip` contains the paper, source, exact checks, review notes and a complete pinned Lean project. `MANIFEST.sha256` lists every payload file; the archive and its checksum sidecar are excluded from that payload list.

## Files and pinned versions

- `docs/paper.pdf`, `docs/paper.tex`: draft paper.
- `lean/TauCone/`: canonical definitions and proofs.
- `lean/palomar/TauCone/Challenge.lean`: independent definitions and 35 target placeholders.
- `lean/palomar/TauCone/Solution.lean`: full independent proof replay.
- `lean/palomar/TauCone/comparator.json`: 35 target statements, standard permitted axioms and NanoDa enabled.
- `lean/palomar/TauCone/formalization.yaml`: official v0.4 metadata with honest source-only status.
- `lean/scripts/Audit.lean`: prepared dependency and axiom audit.
- `lean/scripts/sync_submission.py`: generation and literal synchronization check.
- `lean-toolchain`: `leanprover/lean4:v4.37.0-rc1`.
- Mathlib: tag `v4.37.0-rc1`, pinned commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, with the reference manifest's transitive pins.

## Preparation already completed

The paper's mathematics and key Lean source interfaces were reviewed by a second agent. The full finite exact checks passed. Canonical definitions and theorem interfaces match the independent Challenge/Solution snapshots. No custom axiom declarations or proof holes occur in canonical proofs or Solution. Metadata validates against the official v0.4 schema. The rendered PDF and archive contents were checked. Exact check counts and the precise formal boundary are recorded in `verification/README.md` and `THEOREMS.md`.

## Validation to run later

The following are instructions for the eventual validator, not a record of commands already run:

```sh
cd lean
lake update
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

`lake-manifest.json` is already pinned; a validator should preserve its pinned revisions and inspect any changes produced by `lake update`. Then run the Palomar-supported Comparator against `palomar/TauCone/comparator.json`, with NanoDa enabled as configured. The checker should compare the independent Challenge and Solution modules, not a Solution importing the canonical theorem statements.

No Lean compilation, elaboration, kernel checking, executable axiom audit, Comparator or NanoDa run was performed in preparing this draft. No external Palomar submission has been made. The package is ready to enter that validation/submission workflow, and must not be represented as having passed it.

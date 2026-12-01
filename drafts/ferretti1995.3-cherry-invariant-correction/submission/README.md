# Palomar submission bundle

`package.zip` contains the self-contained question directory, excluding this ZIP and transient build outputs. `manifest.json` records SHA-256 hashes of every bundled payload file. The ZIP has deterministic timestamps and is produced by `python3 checks/package_check.py --bundle`.

The Lean project is in `lean/`. Palomar files follow the reference layout:

- `lean/palomar/CherryCorrection/Challenge.lean`: standalone definitions importing only Mathlib, with 28 intentional theorem placeholders.
- `lean/palomar/CherryCorrection/Solution.lean`: identical theorem headers, with proofs delegated to the substantive library.
- `lean/palomar/CherryCorrection/comparator.json`: all 28 targets, permitted standard axioms, NanoDa enabled.
- `lean/palomar/CherryCorrection/formalization.yaml`: v0.4 metadata, aligned to every numbered paper result.
- `lean/scripts/Audit.lean`: audit commands for the substantive theorems.

The Lean toolchain and dependency commits are pinned. The project builds, both Lean and NanoDa Comparator kernels accept all 28 original targets, and all 181 development declarations pass the transitive axiom audit. `checks/VERIFICATION.md` records these checks and the exact source scope.

The catalogue result is **Partial**: the source does not impose regularity on rational coefficients, and this package does not produce its two requested dependencies. Its regular-elimination obstruction and five-equation cherry-minor chart are verified. The original PR remains open. No Palomar submission or acceptance is claimed.

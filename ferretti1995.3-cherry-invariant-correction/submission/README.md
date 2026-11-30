# Palomar submission bundle

`package.zip` contains the self-contained question directory, excluding this ZIP and transient build outputs. `manifest.json` records SHA-256 hashes of every bundled payload file. The ZIP has deterministic timestamps and is produced by `python3 checks/package_check.py --bundle`.

The Lean project is in `lean/`. Palomar files follow the reference layout:

- `lean/palomar/CherryCorrection/Challenge.lean`: standalone definitions importing only Mathlib, with 28 intentional theorem placeholders.
- `lean/palomar/CherryCorrection/Solution.lean`: identical theorem headers, with proofs delegated to the substantive library.
- `lean/palomar/CherryCorrection/comparator.json`: all 28 targets, permitted standard axioms, NanoDa enabled.
- `lean/palomar/CherryCorrection/formalization.yaml`: v0.4 metadata, aligned to every numbered paper result.
- `lean/scripts/Audit.lean`: audit commands for the substantive theorems.

The Lean toolchain and dependency commits are pinned. The paper, exact computational checks, source provenance and limitations are included. The package has **not** been submitted. The draft proofs are source-reviewed but uncompiled; compilation, kernel verification, transitive axiom audit, Comparator and NanoDa are the remaining formal verification gates. These gates were deliberately left unexecuted in accordance with the task.

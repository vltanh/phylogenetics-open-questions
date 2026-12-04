# Palomar submission source

Extract [submission.zip](submission.zip) for the standalone Lean source under `lean/`. The project pins Lean `leanprover/lean4:v4.37.0-rc1` and Mathlib at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Transitive dependencies are pinned in `lake-manifest.json`.

The paired declarations and Palomar v0.4 metadata live under `lean/palomar/SelectionPruning/`. The draft has three unfinished proofs. Lean, Comparator and NanoDa execution were deferred. The metadata states which results remain paper-only.

Run `python -B checks/verify.py` to execute the synthetic checks and `python -B checks/build_submission.py` to regenerate the archive and verify payload hashes.

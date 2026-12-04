# Palomar submission source

Extract [submission.zip](submission.zip) to access the standalone project under `lean/`. The project pins Lean `leanprover/lean4:v4.37.0-rc1` and Mathlib at revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Transitive dependencies are pinned by `lake-manifest.json`.

The challenge and solution modules, Comparator configuration, and Palomar v0.4 metadata are in `lean/palomar/PIPProfileGibbs/`. Three proofs remain unfinished in the draft. Lean, Comparator and NanoDa execution were deferred. The manuscript and metadata distinguish the algebraic declarations from the paper-level statements.

Run `python -B checks/verify.py` for the independent finite checks and `python -B checks/build_submission.py` to rebuild the archive and verify the payload hashes.

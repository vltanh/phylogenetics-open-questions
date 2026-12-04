# Palomar source submission

Extract [submission.zip](submission.zip) for the standalone `lean/` project. It pins Lean `leanprover/lean4:v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Transitive revisions are in `lake-manifest.json`.

All four proofs in `lean/palomar/LevelWidth/` remain unfinished. Lean, Comparator and NanoDa execution were deferred.

Run `python -B checks/verify.py` for synthetic checks and `python -B checks/build_submission.py` to rebuild.

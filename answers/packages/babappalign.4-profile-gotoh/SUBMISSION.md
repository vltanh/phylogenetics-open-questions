# Palomar source submission

Extract [submission.zip](submission.zip) to obtain the standalone `lean/` project. The project pins Lean `leanprover/lean4:v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Transitive revisions are in `lake-manifest.json`.

The paired declarations and Palomar v0.4 metadata are in `lean/palomar/ProfileGotoh/`. Four proofs remain unfinished. Lean, Comparator and NanoDa execution were deferred.

Run `python -B checks/verify.py` for the synthetic exact checks and `python -B checks/build_submission.py` to rebuild the archive.

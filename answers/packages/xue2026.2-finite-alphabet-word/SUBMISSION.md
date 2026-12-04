# Palomar source submission

Extract [submission.zip](submission.zip) for the standalone `lean/` project. It pins Lean `leanprover/lean4:v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` with transitive revisions in `lake-manifest.json`.

Four proofs remain unfinished in `lean/palomar/AlphabetWord/`. Lean, Comparator and NanoDa execution were deferred.

Run `python -B checks/verify.py` for the exact synthetic comparisons and `python -B checks/build_submission.py` to rebuild the archive.

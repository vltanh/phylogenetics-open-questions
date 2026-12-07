# Standalone Lean source

Extract [submission.zip](submission.zip) to get the standalone Lean project under `lean/`. It pins Lean `leanprover/lean4:v4.37.0-rc1`, Mathlib at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, and the transitive dependencies in `lake-manifest.json`.

The Challenge, Solution, Comparator, and Palomar v0.4 metadata are in `lean/palomar/AnchoredDecoder/`. The metadata records the declaration alignment and scope.

Run `python -B checks/verify.py` for the exact reconstruction census and `python -B checks/build_submission.py` to recreate the archive and verify hashes.

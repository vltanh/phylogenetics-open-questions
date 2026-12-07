# Standalone source archive

Extract [submission.zip](submission.zip) and locate the project in `lean/`. It pins Lean `leanprover/lean4:v4.37.0-rc1` and Mathlib at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The Lake manifest lists the transitive dependencies.

Compile with `lake build` from `lean/`. Use `lake env lean scripts/Audit.lean` for the declaration axiom audit. The Challenge, Solution and Comparator configuration are under `lean/palomar/WeightedCopyQuartets/`. The metadata maps the algebraic identities to their manuscript equations.

From the archive root, run `python -B checks/verify.py` for the direct-enumeration comparisons and `python -B checks/build_submission.py` to regenerate the archive and its checksum.

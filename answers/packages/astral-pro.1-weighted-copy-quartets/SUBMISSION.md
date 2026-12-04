# Palomar submission source

Extract [submission.zip](submission.zip) and locate the Lean project in `lean/`. The package pins Lean `leanprover/lean4:v4.37.0-rc1` and Mathlib at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. `lake-manifest.json` pins the transitive dependencies.

The challenge and solution interfaces and Palomar v0.4 metadata are under `lean/palomar/WeightedCopyQuartets/`. The Lean draft has three unfinished proofs. Lean compilation, Comparator execution and NanoDa verification were deferred. The statement-level alignment is documented in `formalization.yaml`.

The archive preserves the proof draft, prototype and exact synthetic checks. Run `python -B checks/verify.py` for the independent direct-enumeration comparisons and `python -B checks/build_submission.py` to regenerate and check hashes.

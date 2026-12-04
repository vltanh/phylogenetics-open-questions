# Standalone source submission

The archive includes the TeX/PDF, source audit, exact Python reference, synthetic checks and Lean statements. Lean is pinned to `leanprover/lean4:v4.37.0-rc1` and Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Transitive revisions are in the Lake manifest. Rebuild the deterministic archive with `python -B checks/build_submission.py`.

The Challenge and Solution interfaces match statically. Three proofs remain unfinished, with Lean and Comparator execution deferred.

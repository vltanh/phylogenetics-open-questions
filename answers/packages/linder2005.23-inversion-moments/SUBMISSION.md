# Standalone source submission

This package pins Lean to `leanprover/lean4:v4.37.0-rc1` and Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Transitive revisions are in the Lake manifest. Rebuild the deterministic bundle with `python -B checks/build_submission.py`.

Run `lake build InversionMoments Palomar` in `lean/`. The registered statements in `palomar/InversionMoments/comparator.json` use the namespace `InversionMomentsChallenge`. The Challenge lists the obligations. The Solution proves them using the definitions in `InversionMoments.Defs`.

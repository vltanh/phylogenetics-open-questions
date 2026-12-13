# Standalone source submission

This package pins Lean to `leanprover/lean4:v4.37.0-rc1` and Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Transitive revisions are in the Lake manifest. Rebuild the deterministic bundle with `python -B checks/build_submission.py`.

The Challenge and Solution share the InversionMomentsChallenge namespace. The interval-average and identification targets contain proof placeholders.

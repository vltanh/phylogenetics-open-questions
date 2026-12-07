# Standalone source archive

[The archive](submission.zip) includes the pinned Lean project, manuscript and exact witness checks. The Comparator configuration and v0.4 manifest are in `lean/palomar/ToweringPaths/`.

Run `python -B checks/verify.py` from the package root for the finite checks and `python -B checks/build_submission.py` to rebuild the archive. In `lean/`, run `lake build` and `lake env lean scripts/Audit.lean` for the proof and transitive axiom checks.

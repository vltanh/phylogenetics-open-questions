# Standalone source archive

[The archive](submission.zip) includes the pinned Lean project, manuscript and exact checks. The Comparator configuration and v0.4 manifest are in `lean/palomar/ComponentHistories/`.

Run `python -B checks/verify.py` in the package root for the finite checks, and `python -B checks/build_submission.py` to rebuild the archive. In `lean/`, run `lake build` and `lake env lean scripts/Audit.lean` for the proof and transitive axiom checks.

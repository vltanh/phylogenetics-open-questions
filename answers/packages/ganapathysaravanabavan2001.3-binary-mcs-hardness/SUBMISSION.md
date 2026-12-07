# Standalone Palomar archive

`submission.zip` contains the manuscript, exact reference checks and pinned Lean project. Its manifest and checksum identify the payload. Run `python -B checks/build_submission.py` to regenerate it.

Run `lake build` from `lean` and `lake env lean scripts/Audit.lean` for the transitive axioms. The Comparator checks the crossing-cluster obstruction, threshold arithmetic, orientation, anchor optimum and printed finite counterexample. The manuscript supplies the full gadget construction and complexity proof.

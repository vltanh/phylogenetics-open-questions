# Standalone draft

The archive contains the manuscript, finite checks and Lean sources under Apache-2.0. The Lean toolchain and Mathlib revisions are pinned in the Lake files. Challenge and Solution cover the deterministic identities and bound in the Lean project. Build the package with `lake build` from `lean/` and run its axiom audit with `lake env lean scripts/Audit.lean`. Rebuild the deterministic archive with `python -B checks/build_submission.py`.

# Review packet

The original request's named weighted-square case follows from published weighted placement; the robust absolute/minimax sweeps and sharp error certificate remain Claimed. See docs/VERIFICATION.md for the exact source comparison and formal boundary.

Run `python3 checks/verify.py` and `python3 checks/audit.py` (PyYAML and jsonschema required for the latter). From lean/ run the pinned `lake build`, `lake env lean scripts/Audit.lean` and `lake env lake comparator --config=palomar/RobustPlacement/comparator.json`. All ten original targets and both independent kernels pass; the enforcing audit checks 51 declarations.

`python3 checks/build_submission.py` builds the deterministic standalone ZIP; `--check` verifies source parity, member hashes and CRCs. Packaging does not invoke Lean or submit anything externally.

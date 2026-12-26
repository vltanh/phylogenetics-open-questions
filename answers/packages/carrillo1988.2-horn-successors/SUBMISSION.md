# Review packet

The historical pair-projection implementation request is literature Solved by MSA. The output-sensitive Horn successor extension remains Claimed. See docs/VERIFICATION.md for source scope and formal boundaries.

Run `python3 checks/verify.py` and `python3 checks/audit.py` (PyYAML and jsonschema required for the latter). From lean/ run the pinned `lake build`, `lake env lean scripts/Audit.lean` and `lake env lake comparator --config=palomar/ProjectionMoves/comparator.json`. All eight unchanged targets pass con-ron, NanoDa and Lean; the enforcing audit checks 64 declarations.

`python3 checks/build_submission.py` builds the deterministic standalone ZIP; `--check` verifies source parity, member hashes and CRCs. Packaging does not invoke Lean or submit anything externally.

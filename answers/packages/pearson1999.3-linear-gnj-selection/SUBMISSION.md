# Review packet

This is a Claimed complete theoretical selection improvement in GNJ's published scoring model. It fixes a common tie priority and makes undersized-group and history-record conventions explicit. See docs/VERIFICATION.md.

Run `python3 -B checks/test_selector.py` and `python3 checks/audit.py` (PyYAML and jsonschema required for the latter). From lean/ run the pinned `lake build`, `lake env lean scripts/Audit.lean` and `lake env lake comparator --config=palomar/LinearGNJ/comparator.json`. All six unchanged targets pass both independent kernels; the enforcing audit checks 24 declarations.

`python3 checks/build_submission.py` builds the deterministic standalone ZIP; `--check` verifies source parity, member hashes and CRCs. Packaging does not invoke Lean or submit anything externally.

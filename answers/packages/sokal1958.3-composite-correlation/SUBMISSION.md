# Review packet

Verified published refinements answer the broad original question. The interval-target and sharp reversal extensions remain Claimed; see docs/VERIFICATION.md.

Run `python3 -B checks/test_composites.py` and `python3 checks/audit.py` (PyYAML/jsonschema). From lean/ run `lake build`, `lake env lean scripts/Audit.lean` and `lake env lake comparator --config=palomar/CompositeCorrelation/comparator.json`. Nine unchanged targets pass both kernels; the enforcing audit checks 47 declarations.

`python3 checks/build_submission.py` builds the deterministic standalone ZIP; `--check` verifies exact source parity, hashes and CRCs. Packaging does not invoke Lean or submit externally.

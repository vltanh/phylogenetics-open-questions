# Review packet

The raw-attribute reconstruction direction is answered in verified literature; the specialized residual-flow and perturbation extensions remain Claimed. See docs/VERIFICATION.md for the literal source, prior work and formal coverage.

Run `python3 -B checks/test_backbone.py` and `python3 checks/audit.py` (PyYAML and jsonschema required). From lean/ run `lake build`, `lake env lean scripts/Audit.lean` and `lake env lake comparator --config=palomar/RawBackbone/comparator.json`. All seven unchanged targets pass both independent kernels; the enforcing audit checks 53 declarations.

`python3 checks/build_submission.py` builds the deterministic standalone ZIP; `--check` verifies exact source parity, member hashes and CRCs. Packaging does not invoke Lean or submit externally.

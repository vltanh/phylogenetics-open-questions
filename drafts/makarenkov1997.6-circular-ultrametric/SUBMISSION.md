# Review packet

The broad source question is answered by a documented specialization of published contiguity clustering; the all-seams minimax and band extensions remain Claimed. See docs/VERIFICATION.md.

Run `python3 -B checks/test_fit.py` and `python3 checks/audit.py` (PyYAML/jsonschema). From lean/ run `lake build`, `lake env lean scripts/Audit.lean` and `lake env lake comparator --config=palomar/CircularUltra/comparator.json`. All six unchanged targets pass both kernels; the enforcing audit checks 37 declarations.

`python3 checks/build_submission.py` builds the deterministic standalone ZIP; `--check` verifies exact source parity, hashes and CRCs. Packaging does not invoke Lean or submit externally.

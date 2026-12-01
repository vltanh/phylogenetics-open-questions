# Review packet

This is a Claimed, unpublished answer giving certified pair caps and stronger cell-specific pruning. See docs/VERIFICATION.md for the literal source question, prior work, original-model fidelity and formal boundary.

From the question directory run `python3 checks/verify.py` and `python3 checks/audit.py` (the latter needs PyYAML and jsonschema). From lean/ run the pinned `lake build`, `lake env lean scripts/Audit.lean` and `lake env lake comparator --config=palomar/PairBands/comparator.json`. All nine original targets and both independent kernels passed on December 1, 2026; 46 project declarations pass the axiom audit.

`python3 checks/build_submission.py` rebuilds the deterministic standalone archive; `--check` verifies source parity, member hashes and CRCs. Packaging does not run Lean or submit anything externally.

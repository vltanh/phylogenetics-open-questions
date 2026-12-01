# Reproduce the compiled Partial package

From lean/, run `lake build`, `lake env lean scripts/Audit.lean`, `python3 scripts/sync_submission.py --check`, and `lake env lake comparator --config=../checks/integration-evidence/comparator-all-kernels.json`. Both con-ron and nanoda_bin must be on PATH. The original target policy is unchanged.

From this directory, run `python3 checks/verify.py` (SymPy required), `python3 checks/verify_package.py` (PyYAML/jsonschema required), and `python3 checks/package.py --check`. The source archive includes the original published-model equations, paper, metadata, source-fidelity report and portable evidence.

All19 original targets and whole-library/actual-kernel checks passed. The full-distribution question remains Partial and the original PR stays open. No external registry submission or acceptance is claimed.

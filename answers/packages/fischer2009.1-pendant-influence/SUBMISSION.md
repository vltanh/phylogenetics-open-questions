# Reproduce the verified Partial package

From lean/, run `lake build`, `lake env lean scripts/Audit.lean`, `python3 scripts/sync_submission.py --check`, and `lake env lake comparator --config=../checks/integration-evidence/comparator-all-kernels.json`. The original Comparator target list is unchanged; the portable configuration adds actual con-ron and NanoDa. Both executables must be on PATH.

From the package directory, run `python3 -B checks/verify.py`, `python3 checks/verify_package.py` (PyYAML/jsonschema required), and `python3 checks/build_submission.py --check`. The official v0.4 metadata schema is included. The deterministic ZIP contains current source, paper, metadata and portable evidence.

All original targets and the complete own-library audit passed. The broader catalogue question remains Partial and the original PR stays open. No external submission or acceptance is claimed.

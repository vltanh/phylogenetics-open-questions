# Reproduction

From `lean/`, run the original pinned `lake build`, `lake env lean scripts/Audit.lean`, `lake env lake comparator --config=../checks/integration-evidence/comparator-all-kernels.json`, and `python3 scripts/sync_challenge_defs.py --check`. The all-kernel comparison requires `con-ron` and `nanoda_bin` on PATH; it leaves the canonical original configuration unchanged.

From the package directory, run `python3 -B checks/verify.py` and `python3 checks/build_submission.py --check`. Metadata validation uses PyYAML/jsonschema and the included official v0.4 schema. The measured receipt records the exact original formal boundary and actual process results.

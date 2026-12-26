# Standalone verification package

**Claimed complete finite conditional-distribution answer to `ewens1972.1`.**
The statistical input is Ewens’s published conditional law at observed k.
See [docs/VERIFICATION.md](docs/VERIFICATION.md) for source scope and the
formal boundary; no closed-form or polynomial-in-n runtime is claimed.

Reproduce the local checks with Python, PyYAML and jsonschema available:

```sh
python3 checks/verify.py
python3 checks/audit.py
python3 checks/build_submission.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=palomar/EwensEntropy/comparator.json
```

Use Lean 4.37.0-rc1 and the exact Mathlib manifest pin. The unchanged ten
targets pass both NanoDa and Lean kernels. The enforcing full audit
checks 118 library/Solution declarations and permits only the standard
three logical axioms. `Challenge.lean` has ten intentional placeholders.

The deterministic `submission.zip` contains all source, the manuscript
PDF/source, exact pins, metadata/schema and measured verification records.
`SHA256SUMS` hashes each payload file; `submission.zip.sha256` covers the
archive and its embedded manifest. Regenerate with
`python3 checks/build_submission.py`; `--check` verifies exact payload
parity, SHA-256 and CRCs without writing. Building the archive does not
submit to an external registry. No external acceptance or human peer
review is represented.

# Standalone verification package

A published least-squares counterexample answers the original general
reliability question negatively. This package separately contains a
**Claimed** all-symmetric-norm quartet extension. The statistical process
and concentration inputs remain outside the deterministic Lean targets;
see [docs/VERIFICATION.md](docs/VERIFICATION.md).

With Python, PyYAML and jsonschema available, reproduce:

```sh
python3 checks/verify.py
python3 checks/audit.py
python3 checks/build_submission.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=palomar/QuartetFit/comparator.json
```

Use the original Lean 4.37.0-rc1 and exact Mathlib manifest pin. All 14
unchanged targets pass NanoDa and Lean kernels. The full audit checks 91
library/Solution declarations and permits only the standard three
logical axioms. Only Challenge has intentional proof holes.

`submission.zip` contains the source, manuscript PDF/source, exact pins,
metadata/schema and measured verification records. `SHA256SUMS` hashes
every payload file; `submission.zip.sha256` covers the archive and its
embedded manifest. Regenerate with `python3 checks/build_submission.py`;
`--check` validates exact payload parity, SHA-256 and CRCs without writing.
Building the package does not submit it externally; no registry acceptance
or human peer review is represented.

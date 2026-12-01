# Standalone verification package

The original Hein proposal has a verified published regular-fork method.
This package’s exact unrestricted unit-edit extension remains **Claimed**.
See [docs/VERIFICATION.md](docs/VERIFICATION.md) for the separate source
scopes and the limits of the formalization.

With Python, PyYAML and jsonschema available, reproduce:

```sh
python3 checks/verify.py
python3 checks/audit.py
python3 checks/build_submission.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/EditDetour/comparator.json
```

Use the original Lean 4.36.0 and exact Mathlib manifest pin. All nine
unchanged targets pass con-ron, NanoDa and Lean kernels. The full
audit checks198 library/Solution declarations and permits only the
standard three logical axioms. Only Challenge has intentional holes.

`submission.zip` contains all source, the manuscript PDF/source, exact
pins, metadata/schema and measured verification records. `SHA256SUMS`
hashes every payload file; `submission.zip.sha256` covers the archive
and its embedded manifest. Regenerate with
`python3 checks/build_submission.py`; `--check` validates exact payload
bytes, SHA-256 and CRCs without writing. Building it does not submit to
an external registry. No external acceptance or human peer review is
represented.

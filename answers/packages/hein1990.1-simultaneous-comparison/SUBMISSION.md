# Standalone verification package

This package contains our **Claimed** additive local simultaneous unit-edit
comparison and positive-gap extension. Published minimax consensus and
zero-score feasibility are credited separately. See
[docs/VERIFICATION.md](docs/VERIFICATION.md) for the literal source,
original-model comparison and the manuscript/formal coverage boundary.

With Python, PyYAML and jsonschema installed, reproduce:

```sh
python3 checks/verify.py
python3 checks/audit.py
python3 checks/build_submission.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/StarGraphs/comparator.json
```

The original Lean 4.36.0 and exact Mathlib manifest pin are required.
All 12 unchanged targets pass con-ron, NanoDa and Lean default kernels.
The whole-library audit checks 177 declarations including generated/private
helpers and permits only the standard three logical axioms. Intentional
proof holes occur only in Challenge. All original Lean source bytes and
27 theorem/lemma signatures are preserved.

`submission.zip` contains source, manuscript PDF/source, exact pins,
metadata/schema and verification receipts. `SHA256SUMS` hashes every
payload file; `submission.zip.sha256` covers the archive and its embedded
manifest. Regenerate with `python3 checks/build_submission.py`; `--check`
validates exact byte parity, SHA-256 and CRC without writing. Packaging
does not submit externally. No registry acceptance or human peer review
is represented.

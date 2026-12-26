# Standalone verification package

The original higher-dimensional projection bounds are **Literature/Solved**.
The arbitrary ternary-table alignment construction remains separately
**Claimed** and does not establish hardness for published numerical cutoff
regions. See [docs/VERIFICATION.md](docs/VERIFICATION.md) for the primary
published answer, exact model and formal coverage boundary.

With Python, PyYAML and jsonschema installed, reproduce:

```sh
python3 checks/verify.py
python3 checks/audit.py
python3 checks/build_submission.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/HigherProjection/comparator.json
```

Use the original Lean 4.36.0 and exact Mathlib manifest revision. All 9
unchanged targets pass con-ron, NanoDa and Lean default kernels. The full
audit checks 173 library/Solution declarations with only standard logical
axioms. Challenge alone contains intentional placeholders.

`submission.zip` contains source, manuscript PDF/source, exact pins,
metadata/schema and measured verification records. `SHA256SUMS` hashes
every payload file; `submission.zip.sha256` covers the archive and its
embedded manifest. Regenerate with `python3 checks/build_submission.py`;
`--check` validates byte parity, SHA-256 and CRC without writing. Packaging
does not submit externally; no registry acceptance or human peer review
is represented.

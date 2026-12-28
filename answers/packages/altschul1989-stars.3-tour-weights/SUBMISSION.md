# Standalone verification package

This is a **Claimed** target-specific tree-tour certificate and exact
star assignment reduction. Published star half-integrality, endpoint
leaf ordering and assignment methods are credited background. The complete
combinatorial algorithms and their complexity/refinement are manuscript
arguments beyond the formal algebra targets; see
[docs/VERIFICATION.md](docs/VERIFICATION.md).

With Python, PyYAML and jsonschema installed, reproduce:

```sh
python3 checks/verify.py
python3 checks/audit.py
python3 checks/build_submission.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=palomar/TourWeights/comparator.json
```

Use Lean 4.37.0-rc1 and the exact Mathlib manifest revision. All 10 original
targets pass NanoDa and Lean default kernels. The full audit checks 32
library/Solution declarations with only standard logical axioms. Challenge
alone contains intentional placeholders. All original mathematical
models and theorem statements are preserved.

`submission.zip` contains source, manuscript PDF/source, exact pins,
metadata/schema and measured verification records. `SHA256SUMS` hashes
every payload file; `submission.zip.sha256` covers the archive and its
embedded manifest. Regenerate with `python3 checks/build_submission.py`;
`--check` validates byte parity, SHA-256 and CRC without writing. Packaging
does not submit externally; no registry acceptance or human peer review
is represented.

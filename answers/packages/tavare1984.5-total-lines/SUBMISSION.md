# Standalone verification package

The original total-family distribution has a verified **Literature/Solved**
answer. The exact W1/coefficient and certified evaluator remain a separate
**Claimed** extension. The continuous-time construction and convergence
arguments are manuscript proofs beyond the finite-law Lean core; see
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
lake env lake comparator --config=palomar/FamilyCount/comparator.json
```

Use Lean 4.37.0-rc1 and the exact Mathlib manifest revision. All 12 original
targets pass NanoDa and Lean default kernels. The full audit checks 57
library/Solution declarations with only standard logical axioms. Only
Challenge contains intentional theorem placeholders. The single lexical
whitespace correction is recorded separately from proof-mechanics repairs.

`submission.zip` contains source, manuscript PDF/source, exact pins,
metadata/schema and measured verification records. `SHA256SUMS` hashes
every payload file; `submission.zip.sha256` covers the archive and its
embedded manifest. Regenerate with `python3 checks/build_submission.py`;
`--check` validates byte parity, SHA-256 and CRC without writing. Packaging
does not submit externally; no registry acceptance or human peer review
is claimed.

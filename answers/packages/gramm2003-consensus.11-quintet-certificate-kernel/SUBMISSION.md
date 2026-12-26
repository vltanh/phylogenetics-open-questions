# Standalone theoretical kernel package

This **Claimed** preprocessor gives a complete original-format polynomial
kernel for complete unweighted MQI. Prior quartet cleaning already implies
the size bound. The resolution domains are safe, but give no pruning for
k>=n-3. Practical comparisons are unmeasured. See
[docs/VERIFICATION.md](docs/VERIFICATION.md) for source scope and the
manuscript/formal boundary.

With Node, Python, PyYAML and jsonschema installed, reproduce:

```sh
node checks/check.mjs
node checks/check_reduction.mjs
python3 checks/audit.py
python3 checks/build_submission.py --check
cd lean
lake build
lake env lean scripts/FullAudit.lean
lake env lean scripts/SolutionAudit.lean
lake env lake comparator --config=palomar/QuintetKernel/comparator.json
```

Use Lean 4.37.0-rc1 and the exact Mathlib manifest revision. All 7 original
targets pass NanoDa and Lean default kernels. Exhaustive enforcing audits
check 20 declarations in each identical Main/Solution environment,
allowing only standard logical axioms. Challenge alone contains
intentional theorem holes.

`submission.zip` includes all four JavaScript implementation/check files,
Lean, PDF/manuscript, exact pins, schema and measured receipts.
`SHA256SUMS` hashes every payload; `submission.zip.sha256` covers the
archive and embedded manifest. Regenerate with
`python3 checks/build_submission.py`; `--check` verifies byte parity,
SHA-256 and CRC without writing. Packaging does not submit externally.
No registry acceptance or human peer review is represented.

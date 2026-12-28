# Standalone verification package

**Claimed complete answer to `wang1994.1` as stated in the source.**
The fixed-guard obstruction is verified;
alternative constructions for metric approximation hardness are outside
this result. See [docs/VERIFICATION.md](docs/VERIFICATION.md).

Reproduce the local checks with Python, PyYAML and jsonschema available:

```sh
python3 checks/verify.py
python3 checks/audit.py
python3 checks/build_submission.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/StarGuard/comparator.json
```

Use the original Lean 4.36.0 and pinned Mathlib versions. All 16 original
targets pass with NanoDa, con-ron and Lean kernels. The enforcing audit
checks141 library/Solution declarations and only the three standard
logical axioms. The Challenge has 16 intentional proof placeholders.

`submission.zip` is a deterministic standalone source/artifact package.
`SHA256SUMS` hashes every payload file, and `submission.zip.sha256`
covers the archive and its embedded manifest. Regenerate it after edits
with `python3 checks/build_submission.py`; verify exact payload parity,
SHA-256 and CRCs using `--check`. The package includes the manuscript
PDF/source, all Lean files, exact pins, official metadata schema and
executed verification records. Building it does not submit to an external
registry. No external acceptance or human peer review is represented.

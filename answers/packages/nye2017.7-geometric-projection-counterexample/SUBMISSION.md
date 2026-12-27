# Standalone partial-result package

The contribution remains **Partial** for nye2017.7. It proves convergence
to arbitrarily inaccurate projection limits for an explicit family;
general convergence of the original iteration remains open. Keep its
original PR open. The BHV realization and CAT(0) quotient/background
bridges are manuscript arguments; the formal model uses explicit
open-book coordinates. See [checks/REVIEW.md](checks/REVIEW.md).

With Python, PyYAML and jsonschema installed, reproduce:

```sh
python3 checks/verify.py
python3 checks/audit.py
python3 checks/build_submission.py --check
cd lean
lake build
lake env lean scripts/FullAudit.lean
lake env lake comparator --config=palomar/ProjectionFailure/comparator.json
```

Use the pinned Lean 4.37.0-rc1 and Mathlib manifest revision. All 15 original
targets pass NanoDa and Lean default kernels. The enforcing full audit
checks 108 library/Solution declarations, allowing only the standard three
logical axioms. Only Challenge has intentional theorem holes.

`submission.zip` contains the source, manuscript PDF/source, exact pins,
metadata/schema, and measured verification records. `SHA256SUMS` hashes
every payload file; `submission.zip.sha256` covers the archive and its
embedded manifest. Regenerate with `python3 checks/build_submission.py`;
`--check` verifies exact byte parity, SHA-256 and CRC without writing.
Packaging does not submit externally, and no registry acceptance or
human peer review is represented.

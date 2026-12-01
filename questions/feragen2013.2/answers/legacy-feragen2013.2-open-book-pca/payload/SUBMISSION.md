# Palomar submission package

**Result classification: Partial.** This package does not solve the original general question `feragen2013.2`; see [STATUS.md](STATUS.md).

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`:

- Eight-page manuscript in `docs/paper.tex` and `docs/paper.pdf`.
- Ten proof modules in `lean/BookPCA/`, pinned to Lean `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
- Independent `lean/palomar/BookPCA/Challenge.lean`, importing only Mathlib and restating the shared definitions and 35 aligned statements. Its holes are intentional.
- `lean/palomar/BookPCA/Solution.lean`, importing only Mathlib and replaying every proof module in the Challenge namespace, with no intentional holes.
- `comparator.json`, all aligned targets, permitted standard axioms, v0.4 `formalization.yaml`, and official schema snapshot.
- Exact solver, executable mathematical tests, source/static review reports, reproducible replay generator and a future axiom-audit script.

`submission/book-pca-palomar.zip` is deterministic. It includes the source tree and `MANIFEST.sha256`; `submission/SHA256SUMS` hashes the archive. Recreate or check it from this directory:

```bash
python lean/scripts/sync_palomar.py
python checks/static_audit.py
python checks/package.py
python checks/package.py --check
```

## Later formal validation

The requested deliverable is an uncompiled draft. These commands have **not** been run:

```bash
cd lean
lake build
lake env lean scripts/Audit.lean
```

After elaboration, use `lean/palomar/BookPCA/comparator.json` in the Palomar/Comparator workflow and inspect the permitted-axiom result. Source signature equality and full-source replay do not replace kernel validation. The archive is ready to hand off as an explicitly identified **uncompiled submission draft**. If a service requires checked code at intake, its later validation step is still required. No external submission or service acceptance is claimed.

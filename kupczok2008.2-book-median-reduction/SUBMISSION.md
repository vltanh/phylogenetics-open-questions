# Palomar submission package

**Result classification: Partial.** This package does not solve the original general question `kupczok2008.2`; see [STATUS.md](STATUS.md).

The package follows `fischer2025-perfect.3-fixing-taxon-extremum` and contains:

- The paper in `docs/paper.tex` and `docs/paper.pdf`.
- A pinned Lean project in `lean/`.
- `lean/palomar/BookMedian/Challenge.lean`, importing only Mathlib and independently restating the definitions and 21 aligned theorem statements. Its 21 `sorry` terms are intentional challenge holes.
- `lean/palomar/BookMedian/Solution.lean`, importing only Mathlib and replaying all seven proof modules in the Challenge namespace, with no proof holes.
- `comparator.json`, listing every aligned theorem and permitting only the standard Lean axioms `propext`, `Quot.sound`, and `Classical.choice`.
- `formalization.yaml`, conforming to the official v0.4 metadata schema and explicitly reporting uncompiled status.
- A source-sync script, future axiom-audit script, executable mathematical checks, metadata/static-audit report, and source-review record.

`submission/book-median-palomar.zip` is deterministic and includes the above source tree plus `MANIFEST.sha256`. `submission/SHA256SUMS` hashes the archive. Recreate it with:

```bash
python lean/scripts/sync_palomar.py
python checks/static_audit.py
python checks/package.py
python checks/package.py --check
```

## Required later formal validation

The user requested an uncompiled draft, so these commands have **not** been run:

```bash
cd lean
lake build
lake env lean scripts/Audit.lean
```

After successful elaboration, run the Palomar/Comparator workflow with `lean/palomar/BookMedian/comparator.json` and inspect the permitted-axiom result. Static signature equality and full-source replay are useful checks but do not replace kernel or comparator validation. No external submission has been made, and no formal service acceptance is claimed.

The archive is ready to hand off as a clearly identified **uncompiled submission draft**. If Palomar requires a checked package at intake, the later validation step must precede that intake. The metadata does not represent an uncompiled proof as kernel-verified.

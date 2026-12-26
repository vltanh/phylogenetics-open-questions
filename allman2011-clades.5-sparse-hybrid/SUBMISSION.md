# Submission handoff

Result status: **Partial**. This is a prepared package for validation and
submission review; it has not been sent to Palomar.

- Repository: `https://github.com/vltanh/phylogenetics-open-questions`
- Project path: `allman2011-clades.5-sparse-hybrid/lean`
- Comparator path relative to project: `palomar/SparseClades/comparator.json`
- Metadata path relative to project: `palomar/SparseClades/formalization.yaml`
- Targets: 33
- Toolchain: pinned Lean/Mathlib `v4.37.0-rc1`, with copied exact dependency pins.

The Challenge and Solution each import only Mathlib. The Challenge contains
literal standalone definitions and 33 intentional theorem placeholders. The
Solution replays the complete proof bodies of all four canonical modules
against its own identical definitions, with only imports and namespace changed.
It contains no admissions or references to the original project namespace.

Before claiming formal validation:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/SparseClades/comparator.json
```

These commands have **not** been run. The package includes source audits,
exact checks and manuscript sources; the handoff archive is reproducible.
No accepted submission or human author endorsement is implied.

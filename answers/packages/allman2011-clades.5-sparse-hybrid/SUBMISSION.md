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

To replay the executed formal checks:

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/SparseClades/comparator.json
```

The pinned build, target audits, NanoDa, Lean and whole-library audit have passed. The enforcing audit checks 208 declarations. The original definitions, Challenge and all 33 target signatures are preserved; see docs/VERIFICATION.md for proof and interface repairs. The package includes source audits,
exact checks and manuscript sources; the handoff archive is reproducible.
No accepted submission or human author endorsement is implied.

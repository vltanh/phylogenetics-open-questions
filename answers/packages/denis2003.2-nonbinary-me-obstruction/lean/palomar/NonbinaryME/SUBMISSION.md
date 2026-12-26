# Palomar handoff

- Repository: `https://github.com/vltanh/phylogenetics-open-questions`
- Integrated package: `drafts/denis2003.2-nonbinary-me-obstruction`
- Repository project path: `drafts/denis2003.2-nonbinary-me-obstruction/lean`
- Archive project path: `denis2003.2-nonbinary-me-obstruction/lean`
- Comparator configuration: `palomar/NonbinaryME/comparator.json`
- Metadata: `palomar/NonbinaryME/formalization.yaml`
- Paper: `../docs/paper.pdf`

Use the immutable reviewed PR commit in the final submission. This file deliberately does not invent a commit identifier before publication.

The Challenge imports only the three theorem-free definition modules. The Solution imports the proof library and restates every target type literally. `python scripts/sync_package.py --check` validates source equality and the proof-admission scan; it does not invoke Lean.

Before external submission run:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python scripts/sync_package.py --check
lake env lake comparator --config=palomar/NonbinaryME/comparator.json
```

The pinned build passes. The enforcing audit checks all 227 library/Solution declarations and permits only standard axioms. Comparator accepts all 18 original targets with both NanoDa and Lean default kernels. No intentional holes occur in proof modules or Solution. The bundle is prepared for submission; no external submission or acceptance is claimed.

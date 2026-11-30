# Palomar handoff

- Repository: `https://github.com/vltanh/phylogenetics-open-questions`
- Branch: `research/distance-denis2003-nonbinary-20261129`
- Project path: `denis2003.2-nonbinary-me-obstruction/lean`
- Comparator configuration: `palomar/NonbinaryME/comparator.json`
- Metadata: `palomar/NonbinaryME/formalization.yaml`
- Paper: `../docs/paper.pdf`

Use the immutable reviewed PR commit in the final submission. This file deliberately does not invent a commit identifier before publication.

The Challenge imports only Mathlib and repeats the definition-only modules. The Solution imports the proof library and restates every target type literally. `python scripts/sync_package.py --check` validates source equality and the proof-admission scan; it does not invoke Lean.

Before external submission run:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python scripts/sync_package.py --check
lake env lake comparator --config=palomar/NonbinaryME/comparator.json
```

The source draft is complete, with no intentional holes in proof modules or Solution. Lean, kernel, transitive axiom, Comparator and NanoDa checks are **unrun**. The bundle is prepared for those validation/submission steps; no external submission or acceptance is claimed.

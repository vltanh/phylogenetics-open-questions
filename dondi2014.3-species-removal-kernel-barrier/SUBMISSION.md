# Palomar submission preparation

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`.

| Item | Path |
|---|---|
| Pinned Lean project | `lean/` |
| Standalone Challenge | `lean/palomar/SpeciesRemovalKernel/Challenge.lean` |
| Solution | `lean/palomar/SpeciesRemovalKernel/Solution.lean` |
| Comparator configuration | `lean/palomar/SpeciesRemovalKernel/comparator.json` |
| Official v0.4 metadata | `lean/palomar/SpeciesRemovalKernel/formalization.yaml` |
| Paper | `docs/paper.pdf` |
| Source archive | `submission.zip` |

Lean and Mathlib are pinned to `v4.37.0-rc1`, with the reference dependency manifest. The archive contains all source, paper, checks, reports, metadata and exact target signatures. Downloaded dependencies and compiler caches are excluded.

```sh
python3 checks/verify.py
python3 checks/audit.py
python3 checks/package.py
```

Compilation was not required and has not been performed. Before claiming kernel verification or submitting to a service that requires an executed build:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/SpeciesRemovalKernel/comparator.json
```

Comparator permits only `propext`, `Quot.sound` and `Classical.choice`; NanoDa is enabled. Neither has been executed. The Challenge imports only `Defs`; it intentionally contains proof holes. The Solution and proof library do not.

The package is prepared for submission. No external submission or acceptance is claimed.

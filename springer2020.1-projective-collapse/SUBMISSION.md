# Submission handoff

Question `springer2020.1`; **Partial**. The archive is prepared for review, not submitted or accepted.

## Verification still required

With the pinned Lean/Mathlib dependencies available, from `lean/`:

```sh
lake update
lake build
lake env lean scripts/Audit.lean
```

Then run the official Palomar Comparator on `palomar/ProjectiveCollapse/comparator.json`, including its NanoDa verification. Use the official Palomar tooling's current command syntax; no specific installed CLI version was available here. The Challenge is standalone and imports Mathlib only; its definitions are an exact copy of `ProjectiveCollapse/Defs.lean`. Solution statements are synchronized to every public proof theorem. The only allowed proof axioms are `propext`, `Classical.choice`, and `Quot.sound`.

The compiler and all runtime proof checks were intentionally not run. Before any submission, the reviewer must verify the explicit formal boundary in the manuscript and metadata. In particular the code does not build the full n-lineage MSC probability process or reprove the external sampling/limit bridges.

## Archive

`python3 checks/package.py` recreates a sorted, fixed-timestamp ZIP containing the paper, sources, reference program, check results, metadata, dependency pins, license, and source audit. It also regenerates `MANIFEST.sha256` and the archive checksum. Runtime/build debris and the archive itself are excluded from the payload manifest.

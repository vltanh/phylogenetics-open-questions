# Prepared submission

Question: `wawerka2022.5`
Research status: **Partial**
Formal status: **source-reviewed, uncompiled draft**

The prepared project is `lean/`. Its files are:

- `palomar/WeightedLoss/Challenge.lean`: independent statements with exact copied canonical definitions; Mathlib is its only import;
- `palomar/WeightedLoss/Solution.lean`: matching target statements proved from the supplied library;
- `palomar/WeightedLoss/comparator.json`: 19 targets and only standard permitted axioms;
- `palomar/WeightedLoss/formalization.yaml`: v0.4 provenance, fidelity, and alignment metadata;
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`: pinned project;
- `scripts/Audit.lean`: future axiom audit commands.

Every Lean source starts with `module`, uses public imports, and exposes its public declarations. The Challenge is below the current 1,000-line/100-KiB limit. The standalone submission snapshot should use project path `lean`; the repository PR has one question directory and its project path is `wawerka2022.5-weighted-loss-profiles/lean`.

The current work prepares files for review and submission; it does not submit them. Compilation, Comparator/NanoDa checks, human review, and external acceptance are outstanding. The manuscript and metadata explicitly retain the graph implementation/formalization boundary.

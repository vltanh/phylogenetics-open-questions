# Palomar preparation

Project path: `garba2021.2-discrete-geodesics/lean`.
The package follows `fischer2025-perfect.3-fixing-taxon-extremum` with the paper
in `docs/` and independent Challenge/Solution files under `lean/palomar/`.

The Challenge imports Mathlib only and copies the definitions, so it does not
import a purported solution as an assumption. Its 23 proof holes are submission
goals. The Solution imports the ordinary implementation and supplies proofs with
the identical signatures. The comparator permits only `propext`, `Quot.sound`,
and `Classical.choice`; no project-specific axiom is permitted.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python scripts/sync_challenge.py --check
lake env lake comparator --config=palomar/CollisionRegularization/comparator.json
```

These commands are prepared instructions, **not recorded successful executions**.
Compilation was not requested and was not performed. Source and mathematical
review, exact rational checks and source-synchronization checks were performed.
The archive is preparation for a submission, not evidence of acceptance or
registry validation. Metadata says `proved` for supplied proof terms; its notes
explicitly record that those terms are uncompiled drafts.

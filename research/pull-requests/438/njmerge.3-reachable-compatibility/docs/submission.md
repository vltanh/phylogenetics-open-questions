# Palomar preparation and remaining validation

**Research status:** Partial for catalogue question `njmerge.3`.
**Formal status:** source-reviewed uncompiled proof draft, 11 independent targets.

Project path in the repository:

```
njmerge.3-reachable-compatibility/lean
```

Files for Comparator/Palomar:

- `palomar/ReachableNJ/Challenge.lean`: Mathlib-only definitions and 11 intentional targets.
- `palomar/ReachableNJ/Solution.lean`: the same signatures, proved from the library.
- `palomar/ReachableNJ/comparator.json`: exact target list; only `propext`,
  `Classical.choice`, and `Quot.sound` permitted; NanoDa enabled.
- `palomar/ReachableNJ/formalization.yaml`: official v0.4 metadata.
- `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`: pinned Lean/Mathlib project.
- `scripts/Audit.lean`: enforcing compiled axiom audit, prepared but not run.

The Comparator's axiom list is a permitted-axiom policy, not a report of measured
dependencies. Actual theorem dependencies have not been evaluated.

`checks/package.py` creates `palomar-submission.zip` with the complete question directory
(excluding the archive itself, caches, build temporaries and its own sidecar hashes).
`MANIFEST.sha256` identifies the exact included source/PDF/check files;
`palomar-submission.zip.sha256` hashes the archive. The manifest is also inside the archive.
`--check` verifies all hashes, member names, bytes, CRCs and reproducible ZIP metadata.

Before external submission, run the build, enforcing axiom audit and Comparator/NanoDa
commands in the README. Fix any elaboration issues without weakening the targets and
regenerate the archive. The uncompiled status is explicit in the metadata and manuscript;
submission acceptance is not implied by source preparation.

The finite formal scope is detailed in `formalization.md`. The paper's complexity
corollary additionally composes with Steel's established Quartet Compatibility theorem
and elementary encoding/bit-complexity bookkeeping. Those external results are not
hidden as custom formal axioms.

No external Palomar submission has been performed, and source authors have not been contacted.

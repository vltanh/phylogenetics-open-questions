# Palomar submission package

**Prepared, not submitted.** Research status: **Claimed**. Formal status:
source-reviewed proof draft, uncompiled.

The package follows `fischer2025-perfect.3-fixing-taxon-extremum`:

- Project root: `fan2022.1-diverging-kmers/lean`.
- Toolchain: `leanprover/lean4:v4.37.0-rc1`.
- Mathlib: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
- Challenge/Solution modules: `DivergingKmers.Challenge`, `DivergingKmers.Solution`.
- Comparator: `palomar/DivergingKmers/comparator.json`.
- Registry metadata: `palomar/DivergingKmers/formalization.yaml`, official v0.4 schema.
- Targets: 15, listed in `scripts/targets.json`.

The archive `palomar-submission.tar.gz` contains the manuscript/PDF, complete
Lean source and pins, independent challenge and solution, metadata, checks and
research record. `palomar-submission.sha256` identifies the exact archive;
`package-contents.json` records every included file and its SHA-256.

From the question directory, run:

```sh
python checks/validate_package.py
python checks/package.py
```

The following formal validation is pending. From `lean/`, in a normally
configured Lean/Palomar environment:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/DivergingKmers/comparator.json
```

The package supplies code for these checks and requests NanoDa in the comparator
configuration, but no successful execution is claimed. See `COVERAGE.md` for the
exact definitions, model interface and published-background boundaries.

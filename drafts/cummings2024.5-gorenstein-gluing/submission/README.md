# Prepared Palomar submission

**Question:** `cummings2024.5`.
**Mathematical status:** Claimed; negative answer with an arbitrary-size small-sunlet gluing characterization.
**Formal status:** Source-reviewed, uncompiled Lean draft.

This directory contains a deterministic archive and checksums. Preparation is complete; nothing has been submitted to an external service.

## Coordinates

- Repository: `vltanh/phylogenetics-open-questions`.
- Branch: `research/invariants-cummings2024-5-20261129`.
- Project directory: `cummings2024.5-gorenstein-gluing/lean`.
- Challenge module: `GorensteinGluing.Challenge`.
- Solution module: `GorensteinGluing.Solution`.
- Comparator config: `palomar/GorensteinGluing/comparator.json`.
- Registry metadata: `palomar/GorensteinGluing/formalization.yaml`.
- Number of comparison targets: 42.
- Lean/Mathlib: `v4.37.0-rc1`; exact revisions are in `lake-manifest.json`.

## Outstanding formal gate

```sh
cd cummings2024.5-gorenstein-gluing/lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/GorensteinGluing/comparator.json
```

Comparator/NanoDa and the runtime axiom audit have not been run. The theorem statements and proof sources were reviewed; they are not reported as kernel verified. The cited geometry-to-semigroup and duality identifications are explicit external mathematical inputs, as documented in the manuscript and `docs/FORMAL_SCOPE.md`.

## Rebuild and integrity

From the question directory:

```sh
python lean/scripts/sync_interfaces.py --check
python checks/verify_package.py
python checks/build_submission.py
```

`MANIFEST.sha256` lists every payload file. `SHA256SUMS` identifies the archive. The archive uses stable entry order, timestamps, permissions and compression. It includes the manuscript, paper source, complete Lean project, exact checks, source audit and official-schema-validated metadata. It contains no `.lake` cache or generated proof binaries.

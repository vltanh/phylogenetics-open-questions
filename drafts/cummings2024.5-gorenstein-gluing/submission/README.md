# Prepared Palomar submission

**Question:** `cummings2024.5`.
**Mathematical status:** Claimed; negative answer with an arbitrary-size small-sunlet gluing characterization.
**Formal status:** 42 kernel-checked Lean targets.

This directory contains a deterministic archive and checksums. Preparation is complete; nothing has been submitted to an external service.

## Coordinates

- Repository: `vltanh/phylogenetics-open-questions`.
- Original pull request: [#337](https://github.com/vltanh/phylogenetics-open-questions/pull/337).
- Project directory in the repository: `drafts/cummings2024.5-gorenstein-gluing/lean`.
- Challenge module: `GorensteinGluing.Challenge`.
- Solution module: `GorensteinGluing.Solution`.
- Comparator config: `palomar/GorensteinGluing/comparator.json`.
- Registry metadata: `palomar/GorensteinGluing/formalization.yaml`.
- Number of comparison targets: 42.
- Lean/Mathlib: `v4.37.0-rc1`; exact revisions are in `lake-manifest.json`.

## Lean verification

```sh
cd lean
lake exe cache get
lake build
lake env lean -j1 scripts/Audit.lean
lake comparator --config=palomar/GorensteinGluing/comparator.json
```

The pinned build, both axiom audits, and local Comparator passed. Local Comparator used the default Lean kernel with NanoDa disabled. The shipped configuration enables NanoDa. The manuscript and `docs/FORMAL_SCOPE.md` identify the published algebraic results used to connect the Lean arguments to the coordinate rings.

## Rebuild and integrity

From the question directory:

```sh
python lean/scripts/sync_interfaces.py --check
python checks/verify_package.py
python checks/build_submission.py
```

`MANIFEST.sha256` lists every payload file. `SHA256SUMS` identifies the archive. The archive uses stable entry order, timestamps, permissions and compression. It includes the manuscript, paper source, complete Lean project, exact checks, source audit and official-schema-validated metadata. It contains no `.lake` cache or generated proof binaries.

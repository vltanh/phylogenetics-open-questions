# Palomar submission package

## Submission inputs

- Repository: `https://github.com/vltanh/phylogenetics-open-questions`.
- Branch: `main`.
- Repository project path: `drafts/szekely1993.1-canonical-independence/lean`.
- Challenge: `CanonicalIndependence.Challenge`.
- Solution: `CanonicalIndependence.Solution`.
- Comparator configuration: `palomar/CanonicalIndependence/comparator.json`.
- Metadata: `palomar/CanonicalIndependence/formalization.yaml`, schema version `v0.4`.
- Paper: `../docs/paper.pdf`; LaTeX source: `../docs/paper.tex`.
- Challenge target count: 12.

## Pins

- Lean: `leanprover/lean4:v4.37.0-rc1`.
- Mathlib revision: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` (tag `v4.37.0-rc1`).
- The complete dependency closure is recorded in `lake-manifest.json`.
- Comparator permits only `propext`, `Quot.sound`, and `Classical.choice` and enables NanoDa.

## Verification already performed

The pinned build, library and Solution axiom audits, and default-kernel Comparator passed all 12 configured targets. The mathematical review and exact arithmetic checks are recorded in [README.md](README.md) and [checks/results.json](checks/results.json).

## Verification commands

Run from the project path above in an environment with the pinned toolchain:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
python3 scripts/check_package.py
lake env lake comparator --config=palomar/CanonicalIndependence/comparator.json
```

The checked run used the sandboxed Comparator with Lean’s default kernel. The shipped configuration also enables NanoDa.

## Independence of the Challenge

Challenge imports only Mathlib. Definitions between the shared markers are copied byte-for-byte from `CanonicalIndependence/Defs.lean`. Its target statements are repeated unchanged in Solution, which imports the actual proof library. No Solution import occurs in Challenge, and no proof of a target is hidden in shared definitions.

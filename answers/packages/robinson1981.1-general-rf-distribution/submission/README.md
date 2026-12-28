# Palomar submission package

**Claimed result with 13 locally kernel-checked Lean targets.** This archive contains the paper, exact implementation, independent checks, pinned Lean project, standalone Challenge, Solution, metadata and Comparator configuration. It follows the repository's `fischer2025-perfect.3-fixing-taxon-extremum` layout. No external submission has been made.

## Reproduce the bundle

From the question directory:

```sh
python3 checks/verify.py
python3 submission/build.py
python3 checks/verify_package.py
```

The builder fixes archive timestamps, permissions and entry order. Rebuilding without changing payload files produces identical bytes. `SHA256SUMS` records every payload and the final archive; the hash list itself is outside the archive to avoid circular hashes. The PDF is a supplied artifact; reproducing its bytes is not required to reproduce the archive.

## Inputs for formal evaluation

| Item | Path from the question directory |
|---|---|
| Pinned project | `lean/lakefile.toml`, `lean/lake-manifest.json`, `lean/lean-toolchain` |
| Challenge module | `lean/palomar/GeneralRF/Challenge.lean` |
| Solution module | `lean/palomar/GeneralRF/Solution.lean` |
| Metadata | `lean/palomar/GeneralRF/formalization.yaml` |
| Comparator configuration | `lean/palomar/GeneralRF/comparator.json` |
| Axiom inspection commands | `lean/scripts/Audit.lean` |

The Challenge imports only Mathlib and contains its own exact shared definitions. The Solution imports the proof library and states the same 13 targets. Its statements do not import the Challenge's intentional placeholders. Comparator permits only the usual `propext`, `Quot.sound` and `Classical.choice` axioms and requests Nanoda checking.

## Reproduce the Lean checks

Local verification used the pinned build and axiom inspection with a cache matching the dependency lock.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

An installed Comparator replayed all 13 targets with the default Lean kernel. The local run used a temporary copy of `palomar/GeneralRF/comparator.json` with `enable_nanoda` disabled because NanoDa was unavailable. The included configuration enables NanoDa.

`checks/verify_package.py` verifies source and archive consistency. The paper’s Section 6 and `checks/SOURCE_REVIEW.md` describe the remaining graph interpretation and executable scope.

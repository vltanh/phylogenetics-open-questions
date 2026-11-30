# Palomar submission package

**Claimed result; source-reviewed Lean draft, uncompiled.** This archive contains the paper, exact implementation, independent checks, pinned Lean project, standalone Challenge, Solution, metadata and Comparator configuration. It follows the repository's `fischer2025-perfect.3-fixing-taxon-extremum` layout. No external submission has been made.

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

## Checks still to run in the evaluator

The following local commands are supplied for a Lean-enabled environment; **they have not been executed for this draft**:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

Then run the installed Palomar/Comparator evaluator with `GeneralRF.Challenge`, `GeneralRF.Solution` and `palomar/GeneralRF/comparator.json`. The repository reference does not pin a Comparator command-line executable, so no guessed invocation is supplied. Nanoda is enabled in that configuration; its execution and result remain pending.

`checks/verify_package.py` performs source and archive checks only. See `checks/SOURCE_REVIEW.md` and the paper's Section 6 for the exact formalization boundary. In particular, no graph-level kernel verification of the final executable is claimed.

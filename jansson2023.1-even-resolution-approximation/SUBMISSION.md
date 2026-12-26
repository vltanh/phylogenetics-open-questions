# Palomar submission package

The archive `submission/weighted-small-palomar.zip` contains this complete directory, including the paper, exact solver, checks, pinned Lean project and independent Palomar files. No Palomar submission, acceptance or successful proof replay is claimed.

## Submission entries

| Field | Value |
| --- | --- |
| Project root | `jansson2023.1-even-resolution-approximation/lean` |
| Toolchain | `leanprover/lean4:v4.37.0-rc1` |
| Mathlib revision | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |
| Challenge module | `WeightedSmall.Challenge` |
| Solution module | `WeightedSmall.Solution` |
| Namespace | `WeightedSmallChallenge` |
| Target count | 20 |
| Comparator configuration | `palomar/WeightedSmall/comparator.json` |
| Metadata | `palomar/WeightedSmall/formalization.yaml` |
| Paper | `../docs/paper.pdf` |
| Permitted axioms | `propext`, `Quot.sound`, `Classical.choice` |
| NanoDa request | Enabled in Comparator configuration; not executed here |

Challenge and Solution each import **only Mathlib**. They contain identical copied definitions and target signatures. The Solution includes the complete mathematical proof development, so it does not obtain the target statement by importing the Challenge or relying on its placeholders.

## Reproduction

From this directory:

```sh
python checks/verify.py
python lean/scripts/sync_targets.py --check
python checks/solver.py checks/example.json
python checks/package.py
```

The archive uses sorted paths, fixed timestamps and stored file contents. `submission/source-manifest.sha256` records all payload hashes; `submission/SHA256SUMS` records the archive hash. Running the packaging command again without source changes produces the same archive bytes. Generated TeX auxiliary files, Python caches and Lean build directories are excluded.

The following commands are provided for a later Lean-enabled validation environment; **they were not run in this work**:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

After elaboration, run the Palomar/Comparator service with the supplied JSON and its NanoDa option. Compilation and service replay may reveal tactic-level corrections needed in this draft. The source synchronization check must be rerun after any change; regenerate the independent files using `python lean/scripts/sync_targets.py` from the directory root.

The exact-q graph representation/refinement and operational cost accounting are explicit external/algorithmic boundaries, documented in `VERIFICATION.md`. The submission targets are the newly proved moment/allocation and concrete weighted-hierarchy core, together with its supporting finite identities. They do not encode an assumed optimum or claim the original question is fully settled.

# Prepared Palomar submission

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

| Field | Value |
| --- | --- |
| Question | `stelar.2` |
| Project path | `stelar.2-root-optimization-bias/lean` |
| Challenge module | `RootOptimization.Challenge` |
| Solution module | `RootOptimization.Solution` |
| Comparator configuration | `palomar/RootOptimization/comparator.json` |
| Metadata | `palomar/RootOptimization/formalization.yaml` |
| Toolchain / Mathlib | `v4.37.0-rc1` |
| Permitted axioms | `propext`, `Quot.sound`, `Classical.choice` |

The Challenge contains the statement placeholders. The independent Solution contains the shared definitions and proof bodies. The modules import only Mathlib.

## Local validation

```sh
python checks/verify.py
python checks/independent_graph.py
python checks/source_audit.py --schema /path/to/v0.4.schema.json
```


## Lean reproduction

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python scripts/sync_submission.py --check
lake env lake comparator --config=palomar/RootOptimization/comparator.json
```

The finite kernel uses the standard coalescent branch law. The strong law is background.

Run `python checks/build_submission.py` to build the archive and `python checks/build_submission.py --check` to verify its contents.

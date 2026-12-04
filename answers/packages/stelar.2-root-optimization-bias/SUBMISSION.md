# Prepared Palomar submission

This package follows the fixing-taxon reference layout. The pinned build and independent proof replay passed locally.

| Field | Value |
| --- | --- |
| Question | `stelar.2` |
| Project path | `stelar.2-root-optimization-bias/lean` |
| Challenge module | `RootOptimization.Challenge` |
| Solution module | `RootOptimization.Solution` |
| Comparator configuration | `palomar/RootOptimization/comparator.json` |
| Metadata | `palomar/RootOptimization/formalization.yaml` |
| Independent targets | 32 |
| Toolchain / Mathlib | `v4.37.0-rc1` |
| Permitted axioms | `propext`, `Quot.sound`, `Classical.choice` |
| Current proof status | 32 Lean targets accepted by all three kernels |

`Challenge.lean` imports only Mathlib and carries copied definitions from `Defs.lean` and `FiveDefs.lean`. Each target has an intentional placeholder. `Solution.lean` imports the proof library and restates every target exactly, with a completed proof term. No Challenge module is imported by the Solution.

## Completed local validation

```sh
python checks/verify.py
python checks/independent_graph.py
python checks/source_audit.py --schema /path/to/v0.4.schema.json
```

All paths in the actual project and Comparator configuration are relative and portable. The optional schema path is supplied by the reviewer; no private workspace path is required by the package.

## Lean reproduction

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python scripts/sync_submission.py --check
lake env lake comparator --config=palomar/RootOptimization/comparator.json
```

The package records the boundaries for the continuous-time MSC and the strong law.

The repository commit and PR identify the immutable submission source after publication. The deterministic `submission.zip` and SHA-256 payload manifest contain the complete paper, source, license and verification material. Rebuild with `python checks/build_submission.py` and verify with `python checks/build_submission.py --check`. Optional Python dependencies are pinned in `checks/requirements.txt`.

# Prepared Palomar package

This is a prepared research-draft package. It has not been externally submitted.
All compiler, kernel and runtime verification steps below remain to be run.

| Field | Value |
| --- | --- |
| Project in repository | `janssen2021.1-head-move-components/lean` |
| Project in standalone ZIP | `lean` |
| Challenge | `lean/palomar/HeadComponents/Challenge.lean` |
| Solution | `lean/palomar/HeadComponents/Solution.lean` |
| Comparator | `lean/palomar/HeadComponents/comparator.json` |
| Metadata | `lean/palomar/HeadComponents/formalization.yaml` |
| Paper | `docs/paper.pdf` |
| Selected statement targets | 23 |
| Lean / Mathlib input tag | `v4.37.0-rc1` |
| Mathlib commit | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |

The independent Solution imports only Mathlib and includes the complete copied
proof source. The Challenge has identical definitions and theorem headers with
intentional holes in theorem proofs. Neither imports the project's proof library.

## Checks already performed

See [VERIFICATION.md](VERIFICATION.md): mathematical and source review,
exhaustive finite graph checks, source synchronization and metadata validation.
The archive manifest hashes every payload file. No Palomar or Lean runtime pass
is represented by these source-only checks.

## Remaining verification commands

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_sources.py --check
lake env lake comparator --config=palomar/HeadComponents/comparator.json
```

The Comparator uses its standard sandbox and includes the requested independent
kernel replay. Preserve the sandbox; a failed or unavailable runtime check must
be recorded, not bypassed. Compilation was deliberately not required for this
task and has not run.

## Mathematical scope to retain at submission

The 23 targets cover both the exact one-cycle-coordinate theorem and the stated
literal-graph results: local-radius exhaustion, fresh-vertex surgery, and
contextual split/swap realizations. The rooted graph model derives root
reachability from degrees and its increasing ranking. The swap theorem retains
its explicit frontier inequality. No target assumes a normal-form/move
correspondence as a certificate field.

Global arbitrary-DAG extraction, full graph-isomorphism correspondence, and
derivation of the swap frontier condition from cycle coordinates remain outside
the formalization. Python implementations, quantitative path bounds, counting
formulas, and higher-tier components are also outside the targets. The paper and
metadata retain these boundaries. The hand graph proof may support the complete
mathematical first-tier claim, but is not a kernel-checked raw-graph classification.

Rebuild the archive after any source or manuscript change:

```sh
python3 checks/package.py
```

# Palomar submission package

Status: **prepared, uncompiled, not submitted**. The draft contains complete
proof text but has not passed Lean elaboration, the kernel, Comparator, or
NanoDa. No Rust build or end-to-end biological benchmark is claimed.

| Field | Value |
|---|---|
| Repository | `vltanh/phylogenetics-open-questions` |
| Question | `witch-ng.1` |
| Project directory | `witch-ng.1-sparse-consensus/lean` |
| Challenge module | `SparseConsensus.Challenge` |
| Solution module | `SparseConsensus.Solution` |
| Comparator config | `palomar/SparseConsensus/comparator.json` |
| Metadata | `palomar/SparseConsensus/formalization.yaml` |
| Targets | 12 |
| Toolchain | `leanprover/lean4:v4.37.0-rc1` |
| Mathlib revision | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |
| Result label | Partial; mathematical kernel claims pending independent checking |

Use the exact committed revision reported in the PR. The prepared archive and its checksums are included with that revision.

## Files and independence

The Challenge imports only Mathlib and repeats the definitions from
`SparseConsensus/Defs.lean` verbatim. Its 12 intentional proof holes are the
submission targets. The Solution imports the proof library and supplies the
same declarations, with explicit proofs. It does not import the Challenge.
Only the standard axioms `propext`, `Quot.sound`, and `Classical.choice` are
permitted by the Comparator configuration. The prospective axiom list is not a
completed kernel audit.

## Local pre-submission gates

```bash
# From the question directory:
python checks/verify.py
python checks/independent_selector_check.py
python checks/audit_package.py

# In an environment with the pinned Lean toolchain and fetched dependencies:
cd lean
lake build
lake env lean scripts/Audit.lean
```

Then run the installed Comparator against
`palomar/SparseConsensus/comparator.json`, with NanoDa enabled as configured,
and submit that verified revision using the Palomar service's current interface.
No Comparator invocation or external submission has been performed here.

## Review focus

Review the model of forbidden cells and positive coordinate compression, the
Bellman recursion's strict row/column order, the numeric guard bridges in
`Main.lean`, and the boundary-sensitive tie characterization. Check every
statement against `THEOREM_MAP.md`. Array-level Fenwick refinement, complexity,
floating-point behavior, and source-code compilation remain separate from the
formal mathematical targets.

## Packaged deliverable

`palomar-submission.zip` contains the paper, Lean project, independent targets,
implementations, checks, review notes, source audit, and license.
`MANIFEST.sha256` records every payload file; `PALOMAR.sha256` records the
archive. No external submission has been made.

```sh
python checks/build_package.py
python checks/build_package.py --check
```

The builder uses a fixed file order and timestamp, and excludes temporary
files and build caches. Regenerate it after changing any payload.

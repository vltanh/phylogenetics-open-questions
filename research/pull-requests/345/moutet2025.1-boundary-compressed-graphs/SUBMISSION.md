# Palomar review package

**Research status: Claimed. Formalization: Partial.** This archive is prepared
for review, not a record of submission or acceptance. The requested layout is
adapted from `fischer2025-perfect.3-fixing-taxon-extremum`.

`submission.zip` contains the complete directory's manuscript, Lean project,
independent Challenge/Solution, metadata, checks, source/coverage records, and
license. The ZIP has deterministic timestamps and is accompanied by an exact
member manifest and SHA-256 checksum. Unzip it and use `lean/` as the Lake root.

| Item | Path after extraction |
| --- | --- |
| Manuscript | `docs/paper.pdf` and `docs/paper.tex` |
| Lean project | `lean/lakefile.toml`, `lean/lean-toolchain`, `lean/lake-manifest.json` |
| Challenge | `lean/palomar/BoundaryCompression/Challenge.lean` |
| Solution | `lean/palomar/BoundaryCompression/Solution.lean` |
| Comparator configuration | `lean/palomar/BoundaryCompression/comparator.json` |
| v0.4 metadata | `lean/palomar/BoundaryCompression/formalization.yaml` |
| Axiom audit entry point | `lean/scripts/Audit.lean` |
| Paper/formal scope | `COVERAGE.md` |

The Challenge imports only Mathlib. Its definitions are copied byte-for-byte
from the canonical Defs module, and all 16 target headers match the Solution.
The Solution imports the library, not the Challenge. Both raw and compressed
optimality specifications, plus the marginal graph specification, are explicit
parameters of the relevant targets. No new axiom silently supplies them.

## Checks performed

```sh
python3 checks/verify.py
python3 checks/independent_review.py
python3 lean/scripts/sync_targets.py --check
python3 checks/validate_metadata.py
python3 checks/build_submission.py --check
```

The metadata checker needs `jsonschema`; the other Python checks use only the
standard library. The metadata file is JSON-form YAML, valid under YAML 1.2 and
also directly readable as JSON. The official v0.4 JSON schema is included with
its upstream URL in the checker.

## Formal validation still to run

These commands are provided for the recipient; they were **not run** here:

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

After a successful build, run the installed Comparator against
`palomar/BoundaryCompression/comparator.json` and perform NanoDa verification
using that installation's documented command. `enable_nanoda: true` is a
configuration request, not an executed check. The permitted axiom list names
only `propext`, `Quot.sound`, and `Classical.choice`; actual transitive axiom
dependencies have not been measured.

The Lean version is `v4.37.0-rc1`, matching the reference package. The new proofs
are reviewed drafts and may still contain elaboration errors. Concrete DPP
datatype/algorithm refinement, published MRP theorem proofs, and runtime/query
formalization remain outside this package's formal scope.

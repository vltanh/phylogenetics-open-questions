# Palomar submission package

## Project selection

Use project path:

```
mossel2001.1-bounded-degree-counterexample/lean
```

The package follows `fischer2025-perfect.3-fixing-taxon-extremum`, preserving
its Lean toolchain, Mathlib pin, Lake dependency manifest and comparator
configuration structure.

| Role | Path inside `lean/` |
| --- | --- |
| Challenge | `palomar/BurstPipes/Challenge.lean` |
| Solution | `palomar/BurstPipes/Solution.lean` |
| Comparator | `palomar/BurstPipes/comparator.json` |
| Registry metadata | `palomar/BurstPipes/formalization.yaml` |
| Axiom-audit script | `scripts/Audit.lean` |
| Shared-definition check | `scripts/sync_challenge_defs.py` |

The independent Challenge imports only Mathlib and repeats the definitions
verbatim. Its six proof holes are intentional problem stubs. The Solution
imports the proof library and restates exactly the same six theorem signatures.
Only Lean's standard axioms are permitted by the comparator configuration;
NanoDa checking is enabled in that configuration.

## Submission status

**Prepared; not submitted.** A self-contained archive is at
`submission/palomar-package.zip`, with `submission/SHA256SUMS` and the complete
per-file manifest `submission/CONTENTS.json`. Rebuild it with
`python3 checks/package.py`; the script verifies archive CRCs and every stored
content hash. The archive contains the Lean project, dependency pins, manuscript,
checks, metadata, schema and license, under this question directory's name.

The source files contain complete draft proof
bodies, but no Lean compilation, axiom audit, or comparator check has been run.
Do not represent this package as accepted by Palomar or kernel verified.

Completed checks are recorded in `../checks/results.json` and
`../VERIFICATION.md`. Before a submission that requires verified artifacts,
run the build, audit and comparator commands in the README and review the
formal-scope boundary. The `proved` entries in the registry metadata mean that
proof bodies have been supplied, not that a successful build has been observed.

The official v0.4 metadata schema validation passes with zero errors. See
`checks/metadata-results.json` and `checks/ALIGNMENT.md` for the schema pin,
statement alignment and source-scan record.

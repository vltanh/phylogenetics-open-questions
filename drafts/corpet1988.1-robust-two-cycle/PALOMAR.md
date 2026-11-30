# Palomar submission package

This directory follows the Fischer fixing-taxon reference layout. `submission.zip` contains an isolated, self-contained snapshot with `lean/` as the project root, the manuscript, checks, licence, and a SHA-256 manifest.

| Setting | Value |
| --- | --- |
| Project path | `lean` |
| Lean / Mathlib | `v4.37.0-rc1` |
| Challenge | `CorpetCycle.Challenge` |
| Solution | `CorpetCycle.Solution` |
| Comparator | `lean/palomar/CorpetCycle/comparator.json` |
| Metadata | `lean/palomar/CorpetCycle/formalization.yaml` |
| Targets | 21 |
| Allowed axioms for future comparison | `propext`, `Classical.choice`, `Quot.sound` |

The Challenge imports only Mathlib and includes a verbatim copy of shared definitions. It does not import proof modules. Solution statements match Challenge statements exactly and invoke the corresponding library proofs. Challenge holes are intentional; no holes occur in the proof libraries or Solution.

**Readiness:** the files and metadata are prepared for submission and review. The Lean draft has not been compiled; elaboration errors may remain. Runtime axiom inspection, Comparator, and NanoDa are pending. No external submission, acceptance, author endorsement, or human review is claimed.

Rebuild and verify the deterministic archive:

```sh
python3 checks/package.py
python3 checks/package.py --check
```

The root `SHA256SUMS` records every source file included in the archive. The archive includes the same manifest; the ZIP itself is not recursively included. Its entries use stable names and timestamps. For a Git-backed Palomar workflow, place the archive contents in an isolated repository and specify its immutable commit, selected project `lean`, and the configuration/metadata paths above. Those final registration steps are not performed by preparing this package.

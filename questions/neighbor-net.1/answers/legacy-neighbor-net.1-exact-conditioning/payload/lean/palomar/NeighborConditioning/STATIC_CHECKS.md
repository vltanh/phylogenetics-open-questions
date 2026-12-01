# Palomar interface preparation

The following commands were executed successfully from the question directory:

```sh
python lean/scripts/sync_palomar.py
python lean/scripts/sync_palomar.py --check
python checks/validate_package.py
```

The static checks confirmed:

| Check | Result |
|---|---|
| Source-derived canonical definitions | 33, identical in Challenge and Solution |
| Selected theorem headers | 30, identical to their source declarations |
| Challenge imports | Mathlib only |
| Definition namespace | `NeighborConditioningChallenge`, with nested `Certificates` |
| Matrix norm scope | Explicit `Matrix.Norms.L2Operator` |
| Generic finite index variables | Explicit `I`, `J`, and their `Fintype` instances |
| Intended Challenge proof holes | 30 |
| Admissions outside Challenge | 0 found in 7 Lean source files |
| Custom axiom declarations | 0 found |
| Metadata | Valid against the included official v0.4 schema snapshot |
| Lean and Mathlib release | `v4.37.0-rc1` |
| Pinned Mathlib commit | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |

The official schema has one terminal newline (no semantic edits). Its snapshot SHA-256 is
`25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce`.
`interface_manifest.json` records canonical definition and header hashes.
The synchronizer derives its copies from the current library source; it is
a restricted source extractor, not a Lean parser or proof checker.

The Solution repeats the independent definitions and uses the corresponding
library proofs. Their definitions are intended to be definitionally equal;
actual elaboration remains untested. The Comparator configuration allows
only the standard axioms `propext`, `Quot.sound`, and `Classical.choice`, and
enables NanoDa for a future run. This configuration does not establish which
axioms a compiled proof uses.

**Not executed:** Lean compilation, kernel verification, the executable
axiom audit, Comparator, NanoDa, and external Palomar submission. The
supplied `lean/scripts/Audit.lean` imports all proof modules and is intended
to check actual dependencies after a future build. No audit result is
claimed. Archive creation and archive-integrity checks are a separate
packaging step.

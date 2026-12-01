# Verification record

Research and package date: 29 November 2026 (America/Chicago).

## Mathematical and source review

The construction was developed and reviewed in parallel with separate
questions. Review checked the order of the max/min quantifiers, why a scalar
boundary score is insufficient, normalization and dominance, all response
transitions, witness attainability, boundary sensitivity and the calibration
from the unknown distance to a computable alphabet bound.

The public inventory has 19 statements in `lean/ProfileDP/Main.lean` and all their signatures match the original submission.
`lean/scripts/sync_targets.py` copies their full signatures and all shared
definitions into an independent Challenge and generates the matching Solution
and Comparator inventory. The Challenge imports Mathlib only. Its intentional
proof placeholders are excluded from the claimed proof development.

The static audit rejects proof admissions, custom axioms, `unsafe` and
`native_decide` in the proof library and Solution. It checks identical statement
signatures, exact shared definitions, pinned dependency revisions, all target
alignment entries and the official version-0.4 metadata schema. These are
source checks, not Lean elaboration or proof verification.

## Executable checks

`checks/verify.py` independently compares the response-profile program with
exhaustive leaf-character enumeration and independent Sankoff scoring. The machine-readable
record is `checks/results.json`. It also checks agreement-forest certificates,
an unrestricted exact fallback, supplied decomposition orders, malformed
inputs, the degree-three profile bound and recovered witness scores.

The final run passed 347 directed oracle comparisons, four checked
agreement-forest cases, one unrestricted fallback and eight invalid-input
regressions. The rerun reproduced the saved JSON exactly. The example also returned
distance one and a witness with two states and in the unrestricted run.

Observed table sizes on these small inputs describe those checks only; they
are not evidence of practical scaling or a replacement for the theorem.

## Compiled checks

`lake build ProfileDP Palomar` passed with Lean 4.37.0-rc1 and Mathlib commit
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The compiled audit checked 234
declarations in the library and Solution, including all 19 configured targets.
Only `propext`, `Quot.sound` and `Classical.choice` appear as dependencies.
The Challenge and Solution replayed successfully in sandboxed Comparator with
the default Lean kernel. The bundled configuration also enables NanoDa.

The repairs specify classical finite-domain instances at elaboration time
and update the order and finite-sum proofs for the pinned Mathlib APIs.
The mathematical definitions and theorem signatures retain their original scope.

## Reproduce

```sh
python3 checks/verify.py
python3 lean/scripts/sync_targets.py --check
python3 checks/package.py audit
python3 checks/package.py archive
python3 checks/package.py verify-archive
(cd lean && lake build ProfileDP Palomar && lake env lean scripts/Audit.lean)
```

The manuscript PDF is compiled from its supplied TeX source. The deterministic
ZIP is checked against every current source file. Its per-file manifest and
archive SHA-256 record the distributed artifacts.

The paper gives the graph-decomposition construction and complexity argument.
The formal core checks the response program given its stated graph interface.

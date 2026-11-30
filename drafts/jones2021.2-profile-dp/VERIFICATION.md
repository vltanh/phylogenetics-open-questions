# Verification record

Research and package date: 29 November 2026 (America/Chicago).

## Mathematical and source review

The construction was developed and reviewed in parallel with separate
questions. Review checked the order of the max/min quantifiers, why a scalar
boundary score is insufficient, normalization and dominance, all response
transitions, witness attainability, boundary sensitivity and the calibration
from the unknown distance to a computable alphabet bound.

The public inventory has 19 statements in `lean/ProfileDP/Main.lean`.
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
exhaustive leaf-character enumeration and Fitch scoring. The machine-readable
record is `checks/results.json`. It also checks agreement-forest certificates,
an unrestricted exact fallback, supplied decomposition orders, malformed
inputs, the degree-three profile bound and recovered witness scores.

The final run passed 347 directed oracle comparisons, four checked
agreement-forest cases, one unrestricted fallback and eight invalid-input
regressions. An independent agent reviewed the final Lean source and the
relevant pinned Mathlib signatures, including the conditional graph-program
bridge, without finding a concrete defect. The parent agent reran the
executable checks and static audit.

Observed table sizes on these small inputs describe those checks only; they
are not evidence of practical scaling or a replacement for the theorem.

## Reproduce

```sh
python3 checks/verify.py
python3 lean/scripts/sync_targets.py --check
python3 checks/package.py audit
python3 checks/package.py archive
python3 checks/package.py verify-archive
```

The seven-page manuscript PDF is compiled from its supplied TeX source; all
seven pages were visually reviewed with no clipping or overlap. The
deterministic ZIP is checked against every current source file;
the per-file manifest and archive SHA256 detect stale or changed contents.

## Checks deliberately not claimed

- Lean compilation or elaboration.
- Kernel acceptance or an executed transitive axiom audit.
- Comparator or NanoDa execution.
- A formal refinement from Python to Lean, or a formal graph-to-program compiler.
- Exhaustive publication-priority certification or external peer review.
- Palomar submission or acceptance.

`SUBMISSION.md` gives the prepared formal commands and exact archive layout.

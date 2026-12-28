# Verification record

Date: November 29, 2026. Lean toolchain: `leanprover/lean4:v4.37.0-rc1`.
Mathlib is pinned by `lean/lake-manifest.json` to commit
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

## Source proofs

The following files were checked sequentially by the pinned Lean compiler
with `-j1`, using compiled pinned dependencies. The Palomar files used
`-R palomar` so their compiled module names match the Comparator configuration.

| Source | Result |
|---|---|
| `UniformEdit/Defs.lean` | Passed |
| `UniformEdit/Alignment.lean` | Passed |
| `UniformEdit/Distance.lean` | Passed |
| `UniformEdit/Main.lean` | Passed |
| `palomar/UniformEdit/Challenge.lean` | Passed, with exactly four intentional task placeholders |
| `palomar/UniformEdit/Solution.lean` | Passed, without placeholders |
| `scripts/Audit.lean` | Passed; all 11 audited declarations use only the permitted standard axioms |
| `scripts/sync_challenge_defs.py --check` | Passed; copied definitions are byte-identical |

The implementation and Solution contain no `sorry` and no custom axioms.
The audit reported exactly `propext`, `Classical.choice`, and `Quot.sound`
for each of these declarations in namespace `UniformEdit`:

- `Alignment.compose`
- `Restricted.toScript`
- `unrestricted_le_restricted`
- `Script.normalize`
- `witness_restricted_value`
- `witness_script`
- `unrestrictedDistance_le`
- `uniform_cost_characterization`
- `normalizable_iff_threshold`
- `quantitative_gap`
- `witness_triangle_failure`

This covers every numbered result of the paper. The README and paper give
the result-to-declaration map. `lean/scripts/verify.py` reproduces the
sequential source compilation, audit, and definition-synchronization checks.

## Comparator outcome

One invocation of `scripts/compare_exports.py --per-theorem` attempted all
four configured theorem targets. It exported the already compiled Challenge
and Solution separately, retaining the configured permitted axioms,
definition-hole list, sandbox, and NanoDa setting. The original
machine-readable summary is preserved in
[comparator-report.json](comparator-report.json).

| Target in `UniformEditChallenge` | Both exports | Statement comparison | Axiom check |
|---|---|---|---|
| `uniform_cost_characterization` | Passed | Passed | Passed |
| `script_normalization` | Passed | Passed | Passed |
| `quantitative_gap` | Passed | Passed | Passed |
| `witness_triangle_failure` | Passed | Passed | Passed |

Both secondary kernel processes (`Lean default` and `nanoda`) were blocked
before they started checking. Bubblewrap returned the same error for every
target:

```text
bwrap: loopback: Failed to create NETLINK_ROUTE socket: Operation not permitted
```

Accordingly, Comparator's overall result is `not-accepted`, and no successful
secondary-kernel check or Palomar acceptance is claimed. The sandbox was not
disabled and the configuration was not relaxed. These export comparisons
also do not claim a fresh source build inside Comparator's sandbox; direct
Lean source compilation is recorded separately above.

## Illustrations and manuscript

`python3 checks/verify.py` passed eight selected exact-rational cases spanning
positive, asymmetric, zero, and fractional costs, together with a guard that
does not assert the three-symbol necessity result for binary alphabets. This
is an independent illustration of the interface and witness formulas, not a
substitute for the universally quantified Lean proof.

The manuscript was built successfully as a five-page PDF. Two parallel
research agents independently reviewed the mathematical argument and model
scope against the draft and definitions. The PDF layout was reviewed by the
coordinating agent. This records AI review, not human peer review or external
author endorsement.

The original arbitrary-operation-set question remains partial. The proved
classification covers nonnegative uniform insertion, deletion, substitution,
and adjacent-transposition costs over alphabets with at least three symbols.
The sufficient normalization theorem applies to every alphabet; no binary
necessity direction is claimed.

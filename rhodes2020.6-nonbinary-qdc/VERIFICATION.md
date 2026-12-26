# Verification status and statement mapping

**Source-reviewed Lean draft; uncompiled.** Review was performed by the coordinating agent and a separate proof-source agent. No human review, Lean acceptance, runtime axiom audit, Comparator acceptance, or NanoDa acceptance is claimed.

## Paper-to-Lean correspondence

All names below are in `NonbinaryQDC`; the Palomar wrappers use `NonbinaryQDCChallenge` with the same final names. The 18 target signatures are identical in the proof library, Challenge, and Solution.

| Paper statement | Lean declarations | Meaning |
|---|---|---|
| Model preceding Theorem 1 | `star_probability`, `resolved_probability` | The stated model vectors are probability vectors on the specified gap interval |
| Theorem 1 | `star_no_call`, `resolved_calls_sound`, `resolved_exact_calls` | A star makes no call, a false resolution is impossible, and `g > 3ε` gives the exact resolution |
| Theorem 1, common truth-table formulation | `model_calls_sound`, `exact_calls` | The same statements with `none` representing a star and `some r` a resolution |
| Theorem 2 | `midpoint_probability`, `midpoint_indistinguishable`, `midpoint_coordinate_distances`, `no_robust_classifier` | A valid midpoint lies in both radius-`g/3` balls and forces incompatible classifier outputs |
| Theorem 3 | `family_calls_sound`, `family_exact_calls`, `family_decoder_exact` | Pointwise soundness and exactness transfer to the table and any deterministic decoder |
| Theorem 4 | `eventMass_union_bound`, `weighted_table_failure_bound`, `weighted_decoder_failure_bound` | Nonnegative finite weights transfer coordinate error budgets to table and decoder failure |
| Theorem 5 | `eventual_family_recovery` | Finitely many eventual local guarantees have a common threshold, giving eventual table and decoder equality |

The formal deterministic family statement allows an arbitrary index type, a harmless strengthening of the finite-family setting used in the paper. The probability and eventual-recovery results explicitly require finite index/outcome types where needed. The infinity-norm equality in Theorem 2 is represented by bounds on every coordinate plus equality at the designated coordinate.

## Reviewed mathematical details

- The strict cutoff is `h_i > 1/3 + ε`; equality is not called.
- A nonwinner has true probability at most `1/3`, so its confidence bound rules out every false call.
- The winner exceeds the threshold when `2g/3 − ε > ε`, exactly `g > 3ε`.
- The midpoint has coordinates `1/3 + g/3`, `1/3 − g/6`, `1/3 − g/6`, proving the lower bound inside the probability simplex.
- The event union argument assumes nonnegative weights; it does not assume independent quartets.
- Finitely many local eventual indices have a maximum, including empty-family edge cases.
- Conditional concentration with missing taxa requires the **entire deletion pattern to be independent of the entire gene-tree sample**. This was tightened after independent review.

## Explicit external bridges

The paper's application section is separate from its five new formal targets. It uses the published MSC quartet law, Hoeffding's inequality, Borel–Cantelli and occurrence-count convergence, Rhodes' nonbinary quartet-metric theorem, and exact additive-tree reconstruction. None is concealed as a custom Lean axiom. The new finite probability theorem receives coordinate tail bounds as explicit hypotheses.

The Python decoder is implemented and checked; its graph correctness is not a Lean target. In particular, no claim is made that 3,018 finite tree checks prove correctness for all trees. The mathematical application uses an exact additive decoder as the published reconstruction interface.

## Checks actually run

| Check | Outcome |
|---|---|
| Exact rational local cutoff and sharp-boundary checks | 3,027 cases passed |
| Complete nonbinary tree checks, `n = 4,5,6,7` | 4, 26, 236, 2,752 trees; all metric and split comparisons passed |
| Paper compilation | PDF built and visually reviewed; no undefined references or overfull boxes |
| Definition synchronization | Byte-for-byte match |
| Target signatures | All 18 identical |
| Proof source scan | No `sorry`, `admit`, custom `axiom`, `unsafe`, or `native_decide` outside the independent Challenge |
| Challenge independence | Imports only Mathlib; 18 intentional statement holes |
| Comparator and audit inventories | All targets present |
| Formalization metadata | Validated against the official v0.4 schema |
| Archive integrity | Every archived source hash checked against `manifest.json` |

The axiom list in metadata is the intended permitted standard list, not output from a completed axiom audit. `Audit.lean` is supplied for that later check.

## Reproduction

```sh
python checks/verify.py
python lean/scripts/check_sources.py
python lean/scripts/sync_challenge_defs.py --check
python checks/static_package.py
python checks/package.py
```

The first command is a mathematical implementation diagnostic; the next three are source/package checks. None invokes Lean. Submission validation commands are in [SUBMISSION.md](SUBMISSION.md).

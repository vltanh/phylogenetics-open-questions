# Verification status and statement mapping

**AI reviewed and Lean verified.** The pinned Lake build passes. The transitive axiom audit of the library and Solution found no dependencies outside `propext`, `Classical.choice` and `Quot.sound`. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

## Paper-to-Lean correspondence

All names below are in `NonbinaryQDC`; the Palomar wrappers use `NonbinaryQDCChallenge` with the same final names. The target signatures are identical in the proof library, Challenge, and Solution.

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

The application uses the published MSC quartet law, Hoeffding’s inequality, Borel–Cantelli and occurrence-count convergence, Rhodes’ nonbinary quartet-metric theorem and exact additive-tree reconstruction. The finite probability theorem takes the coordinate tail bounds as explicit hypotheses.

The Lean decoder theorem transfers equality of quartet calls through the same decoder. The graph correctness of the Python decoder relies on the exact additive reconstruction argument.

## Verification record

| Check | Outcome |
|---|---|
| Exact rational local cutoff and sharp-boundary checks | Passed |
| Nonbinary tree checks, `n = 4,5,6,7` | All metric and split comparisons passed |
| Paper compilation | PDF built from the manuscript |
| Definition synchronization | Byte-for-byte match |
| Target signatures | Library, Challenge and Solution agree |
| Proof source scan | No `sorry`, `admit`, custom `axiom`, `unsafe`, or `native_decide` outside the independent Challenge |
| Challenge independence | Imports only Mathlib |
| Local Comparator | Lean, NanoDa and verified Con-Ron accepted the Solution |
| Formalization metadata | Validated against the official v0.4 schema |
| Archive integrity | Every archived source hash checked against `manifest.json` |

## Reproduction

```sh
python checks/verify.py
python lean/scripts/check_sources.py
python lean/scripts/sync_challenge_defs.py --check
python checks/static_package.py
python checks/package.py
```

The Python commands check the implementation, sources and package. [SUBMISSION.md](SUBMISSION.md) gives the Lean verification commands.

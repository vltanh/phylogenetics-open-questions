# Verification record

Checked 30 November 2026.

## Lean and Comparator

The default Lake build passed with Lean `v4.37.0-rc1` and Mathlib pinned to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The audit of the substantive declarations and corresponding Solution declarations covered all 19 targets. Their dependencies are limited to `propext`, `Quot.sound`, and `Classical.choice`. The shipped Comparator accepted all 19 targets in both NanoDa and the default Lean kernel.

The repaired `star_decomposition` statement puts parentheses around each pendant deviation in the final sum, matching Lemma 4 of the manuscript. In the archived Lean statement, subtraction fell outside the sum. The other 18 target statements agree with the archived definitions of those targets. The finite check of the two split systems uses elementary Finset identities and Lean's `decide`.

`python3 lean/scripts/sync_submission.py --check` verified that the Challenge copies the shared definitions and that its signatures agree with the Solution. The substantive proofs and Solution contain no admitted proofs or custom axioms. The Challenge has 19 deliberate placeholders. The metadata passed JSON Schema validation against `formalization.yaml` schema v0.4.

## Exact computational checks

`python3 checks/verify.py` passed with exact `Fraction` arithmetic.

- Independent star fitting and pair inner products agreed with the closed formula for all 1,820 positive four-cell profiles through 16 taxa, including all three sign regimes. The first positive crossing order was eight.
- All 93 family profiles for orders eight through 100 had the stated positive score.
- For five positive values of ε, direct path distances on both binary graphs agreed with the cut arrays.
- The arithmetic checks verified the exact scores and margin and 60 square identities for varied signed pendant vectors.
- The certificate prototype returned an improving edge on the eight-taxon example and a nonpositive-score certificate on a quartet example. The example command in the README reproduced the eight-taxon result.

The CLI is an independent Python implementation. The mathematical and source-fidelity limits are described in [LITERATURE.md](LITERATURE.md).

## Release files

The TeX source built to a PDF that was rendered and inspected. `python3 checks/package.py --check` verified that every file in the portable ZIP agrees byte for byte with the current package.

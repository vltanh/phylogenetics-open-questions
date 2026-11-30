# Verification record

**Proof status: source-reviewed and uncompiled.**

## Mathematical checks performed

The checked-in `checks/results.json` records a successful run of
`python3 checks/verify.py` with the following exact checks:

| Check | Recorded coverage |
| --- | --- |
| Symbolic identities | 19 families, including literal subset merging, the recurrence, invariant-region identities, equilibrium equations, the ratio certificate, and weighted linear coefficients. |
| Rational probability laws | 970 physical messages and 4,850 message/channel cases, including endpoints. |
| Blind contraction factor | 198 rational parameter cases supporting the unrestricted certificate. |
| Independent stochastic interpretation | 4,434 complete hidden-state assignments over heights 0, 1, and 2 and six rational channels; only leaves are passed to the literal Fitch algorithm. |
| Algebraic constants | Rational root isolation and interval arithmetic for `r`, `w`, `kappa`, `theta_star`, and `q_star`. |

The certified displayed intervals are

```
762400284233/10^12 < theta_star < 762400284234/10^12
841600189488/10^12 < q_star     < 841600189489/10^12.
```

All polynomial and probability checks use symbolic expressions or exact
fractions. Decimal values in the JSON file are display summaries of rational
intervals. Finite examples are supporting checks, not substitutes for the
all-height proof.

## Independent review performed

Separate agents reviewed the recurrence/invariant-region argument and the
uniform reconstruction bridge. The latter review checked the blind entry
certificate, ratio and total-coordinate contractions, the weighted error
contraction, the `32` perturbation constant, local signal growth, and the scalar
barrier. It found no mathematical or scope blocker in the claimed theorem.
This is internal source review, not external human peer review.

The seven-page manuscript PDF was rendered and visually reviewed by the
coordinating agent. Paper and Lean statement scopes were compared directly.

## Reproduction

From the question directory:

```bash
python3 -m pip install -r checks/requirements.txt
python3 checks/verify.py
python3 lean/scripts/sync_submission.py --check
python3 checks/make_submission.py
python3 checks/check_package.py
```

The source-sync command compares the independent Challenge definitions and
21 paired target statements with implementation source and scans for admission
tokens. The package commands construct the deterministic archive and check the
metadata schema, source synchronization, and manifest/archive consistency.
See `SUBMISSION.md` for the separate Lean/Palomar workflow. Lean and Mathlib are
pinned to `v4.37.0-rc1`.

## Not performed

Lean compilation, kernel replay, execution of `#print axioms`, Comparator,
NanoDa, external Palomar submission, acceptance, and human peer review were
not performed. Admission-free source is not a claim of successful elaboration
or of an executed axiom audit.

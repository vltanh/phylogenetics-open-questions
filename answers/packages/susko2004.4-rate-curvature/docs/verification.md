# Verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

## Scope

Lean proves the distinct-zero upper bound for arbitrary finite supports, the two-rate phase diagram via the roots and odds, a rational witness, a positive-support tail bound and the rate-lattice reduction. Multiplicities, sharpness and smooth densities are manuscript arguments. Sturm isolation and certificate checking are external.

## Mechanism

Expanding the first two moments gives cross coefficient 2ab−β(b−a)². The ratio of the atom contributions decreases strictly for distinct rates. For a common rate lattice the exponential substitution is injective and converts distinct zero times into distinct polynomial roots. For the support bound the Rolle argument removes the smallest rate in the denominator at each step. Its last term forces a nonzero coefficient in the final exponential sum.

## Arithmetic checks

- Exact rational arithmetic: 27 comparisons of the raw derivative numerator with its quadratic factorization, also checking the completed-square identity.
- The rational witness: mean one and three exact polynomial values with signs +, −, +.
- Classifier boundaries: subthreshold, threshold double root, both simple roots at time zero, a true invariant atom, and zero/one/two positive-time changes.
- Extreme rational input: scaling the witness rates by 10^400 preserves the exact two-change classification and returns null with explicit warnings for unavailable floating-point displays.
- Seventy-digit Decimal centered differences of the actual correction at three distances, confirming all three curvature signs.
- Seven arbitrary-finite certificates: the three-rate four-change example, a single rate, the identically zero law, an invariant atom, repeated rates, a double root, and a root at time zero. A separate checker reconstructs the numerator with Fraction arithmetic, recomputes rational signed-remainder sequences and root counts, checks multiplicity through repeated polynomial gcds, and verifies every complementary sign sample.
- Static source audit: independently copied definitions, identical Challenge/Solution/implementation signatures, matching Comparator targets, dependency pins, and absence of proof holes/custom axioms in implementation and Solution.
- Mathlib source lookup at pinned commit 31ce06eaadf4a200c0e1407c5f10953cf606b8f8 for the calculus and finite-sum API names.

The executable checks are in checks/verify.py, checks/verify_finite.py and checks/audit_sources.py. Their output is recorded in checks/results.txt. The plot generator is separate and illustrates the two-rate example. The three-rate four-change example is an exact computational certificate, not an additional Lean-formalized example theorem.

The uniform shape bounds in [NEXT_WORK.md](NEXT_WORK.md) use rational arithmetic.

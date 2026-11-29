# Verification record

Date: 2026-11-29. This is a reviewed mathematical/formalization draft, **not a compiled
Lean certificate**. The user explicitly requested draft Lean with no compilation needed.

## Mathematical and source review

- Read Waterman (1984), pp. 335–336, and Miller–Myers (1988), pp. 98–101.
- The source defines a historical admission set before introducing a separate
  removal/suspension refinement. The paper and README preserve that distinction.
- The all-alignments lower bound and common-prefix witness prove the true DP distance;
  it is not an assumed input formula.
- The horizontal minimum covers both `k≤i` and `k>i` and has an explicit attaining index.
- The candidate theorem includes equality cases for general gap functions.
- The strict-concavity example is fixed independently of the input length and has
  positive, decreasing increments.
- Raw scan rows and columns are indexed `1..n`. This is retrospective enumeration of
  admitted historical indices, not a full online operation count.
- Permanent domination is proved, so no claim about the hard case of refined pruning is
  inferred from this example.
- Miller–Myers' earlier empirical cubic observation is credited prominently; independent
  random-input average-case behavior is left open.
- The mismatching-homopolymer extension subtracts the potential `r(i+j)` from an actual
  arbitrary alignment trace, for constant available pairing cost `2r`, `0≤r≤1`. Its
  adjusted gap cost stays strictly increasing even at the boundary `r=1`. Attainment and
  the actual horizontal minimum are proved before deriving the candidate sets.

## Executed checks

`python checks/verify.py` passed using exact `fractions.Fraction` arithmetic. See
[`checks/results.json`](checks/results.json) for the complete counts. The checker evaluates
the original DP independently of the formulas before comparing them.
This includes 66 mismatching-homopolymer cases with mismatch costs `0, 1/4, 2/3, 1, 3/2, 2`
and lengths 0–10, in addition to the 1,524 identical-input/scoring cases.

`python checks/verify_sources.py` checks:

- standalone Challenge imports only Mathlib;
- copied definitions match the proof library byte-for-byte;
- all 22 Challenge and Solution signatures agree;
- the target list agrees with Comparator and the paper map;
- library/Solution contain no admitted proofs or extra axioms;
- source fingerprints are recorded.

The static checks do not establish Lean elaboration or kernel correctness.

## Prepared, not executed

- Lean 4.37.0-rc1 build and its pinned Mathlib revision.
- `scripts/Audit.lean`: axiom audit for 41 public library theorems and 22 wrappers.
- Palomar Comparator and NanoDa verification.

The only intended additional axioms permitted by the Comparator configuration are Lean's
standard `propext`, `Quot.sound`, and `Classical.choice`. No audit output is represented
as having been generated.

## Remaining review

Run the prepared Lean, Comparator and NanoDa checks; correct any elaboration issues.
Obtain independent human mathematical review and a more extensive historical-priority
audit before asserting a new published resolution. This package settles only the
deterministic worst-case candidate-size interpretation of `waterman1984.1`.

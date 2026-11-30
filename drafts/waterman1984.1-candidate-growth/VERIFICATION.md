# Verification record

Date: 2026-11-29. All 22 formal targets passed the pinned Lean build, declaration audit,
and Comparator replay in Lean and Nanoda.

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

The pinned Lean 4.37.0-rc1 build and both the full declaration audit and
`scripts/Audit.lean` passed. The 182 project declarations use only
`propext`, `Quot.sound`, and `Classical.choice`. Comparator replay verified all 22
targets in Lean and Nanoda using the independently exported environments from the shared
dependency cache.

The proofs cover deterministic worst-case historical candidate size for
`waterman1984.1`. The manuscript and PDF record the initial source audit.

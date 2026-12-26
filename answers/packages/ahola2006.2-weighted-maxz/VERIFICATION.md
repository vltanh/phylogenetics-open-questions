# Verification record

## Mathematical and source review

The assigned agent and coordinating agent reviewed the source model, literature boundary, complete scalar criterion, fixed-scoring-family caveat, spectral generator reconstruction, and tree recurrence. The paper states the exact supplied spectral representation used in Lean. The model-validity and CTMC spectral reduction background is identified separately.

Corrections during review included the fixed-matrix counterexample, the clonal-support condition, explicit F81 matrix reconstruction, summation-order proof steps, and the distinction between a joint-probability matrix and a stochastic transition matrix.

## Executed evidence

Commands from this directory:

    python checks/verify.py
    python checks/independent_hidden_states.py
    python checks/weighted_maxz.py checks/example.json
    python lean/scripts/sync_challenge_defs.py --check

The exact tree checker independently enumerates root-to-leaf paths and computes pair distances from their common prefixes; it compares the full quadratic sum with the recurrence on all binary shapes through seven leaves, under three deterministic weight patterns.

Results:

- 591 weighted tree instances; 1,773 exact full pair-sum comparisons.
- 585 separated-support cases with strict modal-factor inequalities; 6 clonal-support cases with factor one.
- 73,875 exact spectral-envelope certificates.
- A literal four-state example with contrast multipliers 3/4 and 5/8 and identical indicator multipliers 2/3.
- The coordinating agent's independently written hidden-state audit enumerates 1,024 assignments, giving 64 observed leaf patterns. Nine modal covariances and nine arbitrary row variances/envelopes agree exactly. Its three modal factors are distinct; its four indicator rows share factor 40771/91125.
- Static checks compare all shared definitions and 20 Challenge/Solution signatures, scan proof files for admissions or added axioms, and check dependency pins and Palomar file limits.
- Metadata validates against the official formalization.yaml v0.4 schema.
- The six-page manuscript was compiled twice, rendered to PNGs, and visually inspected on every page. Final compilation has no overfull/underfull boxes or LaTeX warnings.

The prototype uses floating-point eigendecomposition. Numerical validation is not an interval certificate. Its tree traversal is iterative and avoids Python recursion limits in the evaluator.

## Formal correspondence

Every numbered finite paper statement maps to declarations in the manuscript's final table. The independent Challenge imports Mathlib only and embeds the exact definitions; the Solution imports the proof library and repeats the target headers word for word.

rawCovariance expands literal supplied two-taxon joint probabilities. Its spectral form is proved by finite sum algebra; it is not a field assumed in the spectral-basis structure. The all-direction theorem quantifies over actual residue scoring functions, not only a selected score matrix.

The tree specification explicitly enumerates leaf depths and ordered pair distances. The proof establishes the recurrence's equality to that specification and an exact operation-count recurrence. Bit complexity, floating-point rounding, Python refinement, and the general CTMC diagonalization theorem are outside the formal targets.

## Formal verification

Lean `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` built the proof and Palomar libraries. All 20 Solution targets depend only on `propext`, `Quot.sound`, and `Classical.choice`. The default Comparator accepted all 20 targets under both the Lean default kernel and NanoDa.

These targets cover exact first- and second-moment ingredients through the supplied joint kernel, with the main results on covariances and variances. The prototype evaluates the resulting weighted maximum of the standardized rows. The inferential null law of that maximum remains outside the result.

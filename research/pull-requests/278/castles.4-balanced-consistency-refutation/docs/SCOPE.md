# Scope and exact correspondence

**Question `castles.4`: Claimed (solved).** This is a rigorous strengthened
refutation of consistency of original CASTLES, building on the authors' prior
recognition of approximation bias.

## Original model

The rooted topology is `((A,B),(C,D))`. The two below-root coalescent lengths,
their two rates, the above-root rate, and all four terminal SU lengths are
strictly positive. Arbitrary such values are realizable by selecting a root
time greater than both coalescent lengths (with constant population units),
then selecting positive pendant mutation rates. The target internal length
is the sum of the two root-adjacent SU lengths.

Genes are independent and identically distributed, error-free, complete,
single-copy unrooted metric quartets. Root suppression is part of the observed
edge definition. Rates need not be equal between populations.

The exact ten balanced conditional means are published model background.
Their continuous-time derivation is not reimplemented in Lean. The independent
symbolic checker reconstructs them from literal merger histories, and the
paper explains finite first moments from bounded within-population durations
and exponentially distributed above-root holding times.

## Literal implementation

Repository: <https://github.com/ytabatabaee/CASTLES>.

- File: `castles_quartets.py`.
- Revision: `93d6e31cac551f9b34c1ff8fae3ebb6dfc3a555e`, 21 May 2023.
- Git blob: `851d2b07bc1f8cfbad8b0ffe6eb05311a046bef3`.
- SHA-256: `5f5d694fdab4569327e6b10f1895cd507e6ed62dd022fe56bd059fa4ba6834ee`.
- The licensed snapshot in `checks/upstream/` is byte-identical.
- Later inspected revision `53c4d8db421e5b91d952250a774ad1a4c138b009` retains the
  same four-taxon internal formula and direct balanced terminal assignments.

The analysis uses real arithmetic for the scalar code expressions. It is not
a model of NumPy rounding. The 2023 quartet path writes raw terminal values
directly; it does not use the generic later `abs` helper. The paper also mentions
negative-terminal replacement in its practical method. This difference does
not affect the internal counterexamples.

Empirical conditional means in Lean use normalized sums. `boolean_count_complement`,
`normalized_ratio`, `normalized_nonmatch_ratio`, `pseudocount_identity`, and
`empirical_eq_author` prove agreement with source count arithmetic for positive
sample size. `eventually_regular_code_domain` establishes positive class counts,
positive nonmatching internal mean, matching mean greater than nonmatching mean,
and a topology parameter strictly between zero and one. Therefore the log and
divisions agree with ordinary real arithmetic eventually. An arbitrary total
completion on the finite irregular startup segment does not affect the result.

## Sampling theorem

`Gene` is a matching flag paired with its five actual observed edge lengths.
The eleven `channel` functions are the matching indicator, its five length
products, and the five nonmatching length products. Measurability is proved.
The formal assumptions are:

1. Pairwise independent, identically distributed gene observations under a probability measure.
2. Integrability of the eleven one-gene channels.
3. The stated published MSC one-gene expectations.

Full IID sampling satisfies these assumptions. No empirical convergence, bias
sign or desired estimator conclusion is assumed. Mathlib's real strong law is
applied to each measurable channel composition, then positive conditional
probability ratios and the pseudocount limit are proved. The source rule's
actual limit follows, including its fallback branch. A convergent-in-probability
subsequence contradiction excludes ordinary statistical consistency.

## Claims

- Exact internal and terminal population limits for the original balanced rule.
- Exact internal bias sign from a concrete quadratic expression.
- Empty correctness locus for the full **raw** vector on all positive balanced points.
- One positive sign-switch threshold along every below-root rate direction.
- Exact positive witnesses with strict rational error bounds.
- Inconsistency after lower clipping of terminal outputs, on the explicit domain
  where every true terminal length exceeds the floor.

The common clipping operation formalized is `max(floor, value)`, leaving the
internal branch unchanged. The stronger raw-vector theorem is not silently
extended to arbitrary postprocessing or floor-boundary cases. The two explicit
internal witnesses also refute the paper's negative-terminal-only replacement
policy, since it leaves their incorrect internal estimates unchanged.

## Remaining separate questions

Consistency of CASTLES-Pro, parameter submodels for other estimators, full
gene-distribution identifiability, and sufficient additional moments are not
settled here. No larger-tree universal claim beyond the four-taxon refutation
is necessary or made. These limitations do not make the selected yes/no
consistency question partial: one admissible failure suffices, and we prove more.

## Verification status

Complete source-reviewed Lean proof draft; no compilation, kernel check,
axiom audit, Comparator or NanoDa execution. Independent Challenge and Solution
each import only Mathlib. Pinned dependencies and exact header synchronization
are supplied. Python computations are checks, not proofs extracted from Lean.

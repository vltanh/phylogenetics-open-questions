# Polynomial pruning for arbitrary-taxon JC coalescent probabilities

**Research status: Claimed.** This package answers `richards2021.1` in its JC69 setting: full site-pattern probabilities on arbitrary numbers of taxa, exact integration over the published Yule waiting-time prior, and direct finite full-tree posterior calculations. See [STATUS.md](STATUS.md) for the exact claim and remaining scope.

## Result

For a specified DNA pattern on a binary species tree with (n) sampled taxa, the conditional algorithm uses **(O(n^6)) real-arithmetic operations and (O(n^3)) working memory**, without enumerating gene trees or (4^n) Fourier assignments. Positive coalescence and mutation rates may differ between populations.

The state is a triple of nonzero JC Fourier-charge counts. Its sparse generator has only six possible merger types. Although there are (O(n^3)) states, an explicit degree-(n+1) polynomial annihilates the generator. A population matrix exponential therefore acts through a degree-(n) interpolation polynomial.

A finite symbolic extension integrates independent exponential species waiting times exactly, including the published Lily Yule prior. It computes both the published product of prior-marginal site probabilities and the distinct Bayesian evidence for independent sites sharing species ages. Full-table output, symbolic prior integration and topology enumeration can be exponential; their cost is not included in the polynomial conditional bound.

## Deliverables

- [Paper PDF](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Lean library](lean/PatternPruning/Main.lean): actual count generator, pruning, annihilator, matrix-exponential identity, degree support, root recurrence, cost inequalities, and actual one-site/alignment prior integrals.
- [Proof map](docs/PROOF_MAP.md), with explicit external-background and implementation boundaries.
- [Independent Challenge](lean/palomar/PatternPruning/Challenge.lean), [Solution](lean/palomar/PatternPruning/Solution.lean), [metadata](lean/palomar/PatternPruning/formalization.yaml) and [submission instructions](SUBMISSION.md).
- Executable exact and interval algorithms, examples and independent checks in `checks/`.

**Formal status:** The pinned full build, all 33 original target axiom audits and both Lean and NanoDa Comparator kernels pass. A complete audit covers 965 library and independent Solution declarations, with only `propext`, `Quot.sound` and `Classical.choice` as dependencies. The independent Challenge has 33 intentional holes; the library and Solution have no admissions or custom axioms. No external submission is claimed.

All 92 original theorem headers are preserved after escaping the reserved identifiers `λ` and `hλ`; `Defs.lean` and the comparator configuration are byte-identical to the archived PR. Proof repairs normalize finite products/sums, retain recursive call boundaries during rewriting, and use the pinned Mathlib matrix-exponential transparency convention. The challenge generator now finds the top-level theorem assignment instead of cutting at a named argument, and removes only the 33 configured target proofs while retaining all 59 supporting proofs. No target or model was weakened.

## Run the algorithms

From this directory:

```sh
# Exact conditional probability; ages are multiples of log(2).
python3 checks/pruning.py checks/examples/five.json --pattern AACGT

# Complete 4096-entry six-taxon table, with exact rational probabilities.
python3 checks/pruning.py checks/examples/six.json --all --output six-table.json

# General rational times; ages now use ordinary time, not log(2) units.
python3 checks/intervals.py checks/examples/five.json --pattern AACGT --digits 30

# Exact Yule-prior probability; ages now denote event ranks 1,...,n-1.
python3 checks/prior.py checks/examples/five.json --pattern AACGT

# Full rooted five-taxon posterior using the published Lily convention.
python3 checks/prior.py checks/examples/posterior-five.json --posterior lily

# Independent sites sharing one set of species ages.
python3 checks/prior.py checks/examples/posterior-five.json --posterior shared
```

The three time conventions are intentional and printed or documented by each command. Exact conditional mode requires every exit-rate/time exponent to be a nonnegative integer; interval mode handles general nonnegative rational branch times. Prior mode requires a ranked binary topology. JSON rates and ages may be integer values or rational strings such as `"3/2"`.

Conditional and prior calculations use the Python standard library. The complete check suite additionally uses `mpmath` for an independent 100-digit two-taxon comparison. The interval evaluator itself does not trust floating-point exponentials: it uses rational Taylor bounds, substochastic uniformization, a Poisson-tail bound and outward fixed-point rounding.

## Verification

```sh
python3 checks/verify.py
python3 checks/independent_prior_check.py
python3 lean/scripts/sync.py --check
```

The recorded checks include positive normalized full tables for five and six taxa; exact generator annihilators through capacity ten; six exact leaf marginalizations; all 105 rooted five-taxon posterior weights; and an independent exact labeled-lineage oracle on 86 canonical pattern cases. That oracle retains zero-charge lineages and uses exponential-race recursion, independently of interpolation and count compression. A two-site check also distinguishes shared-age evidence from a product of site marginals. See [results](checks/results.json) and [independent results](checks/independent-prior-results.json).

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`. Deterministic submission archives are built after coordinating review; see [SUBMISSION.md](SUBMISSION.md).

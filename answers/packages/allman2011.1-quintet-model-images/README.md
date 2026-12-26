# Polynomial invariants of unrooted gene trees and exact quintet membership

[Catalogue question](../../../questions/allman2011.1.json) · [Manuscript](docs/paper.pdf) · [Verification](VERIFICATION.md)

For each degree d and fixed species topology the entire invariant space through degree d is the nullspace of a rational matrix. Assign a distinct prime to each edge and evaluate at successive reciprocal powers up to the size of the d-fold sumset of the coalescent exponent support. A six-taxon quadratic excludes a positive mixture in the affine hull of the model. For rooted quintets explicit equations and inequalities characterize the full stochastic images and fixed-shape fibres.

## Computing the invariant space

In `checks/`, `kingman.invariant_basis(tree, degree)` accepts a nested binary tuple of distinct nonnegative integer leaf labels and a nonnegative degree. It returns the unrooted split keys, monomials as tuples of indices into those keys, and a rational nullspace basis in monomial order. The empty tuple denotes the constant monomial. Each edge uses a distinct prime. The sample size follows from the possible sums of coalescent rates on each edge. History enumeration and exact row reduction are intended for small examples.

```python
from kingman import invariant_basis
keys, monomials, basis = invariant_basis((((0, 1), 2), (3, 4)), 2)
```

## Exact quintet membership

The [published formulas](https://doi.org/10.1007/s00285-010-0355-7) supply the forward probabilities. On any shape the first test is that encoding the decoded coordinates reproduces the input vector. For the endpoint extension the remaining conditions are given below.

| Rooted shape | Necessary and sufficient coordinate conditions |
|---|---|
| Balanced `(((a,b),c),(d,e))` | `0 ≤ X,R ≤ 1`, `M = XR`, `XR³ ≤ N ≤ XR` |
| Caterpillar `((((a,b),c),d),e)` | `0 ≤ X,Y ≤ 1`, `M = XY`, `N = MY²`, `0 ≤ P ≤ N` |
| Pseudocaterpillar `(((a,b),(d,e)),c)` | `0 ≤ X,Y ≤ 1`, `M = XY`, `0 ≤ P ≤ M` |

For balanced trees, `Y = sqrt(N/(XR))` and `Z = R/Y` recover parameters whenever `XR > 0`. For the other shapes, `W = P/N` or `W = P/M`, where `W = exp(-6z)`. Explicit zero-denominator cases complete the proof. The paper specifies the finite and strictly positive variants. Two normalized, strictly positive counterexamples show why the published linear equalities and strict probability orders alone are insufficient. One lies on the unrestricted real parameterization but outside its physical domain.

## Deliverables

- [Draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex).
- [Palomar package](lean/palomar/QuintetImages), independent Challenge/Solution modules, comparator configuration and v0.4 metadata.
- [Exact classifier](checks/classify.py), [independent Kingman-history oracle](checks/kingman.py), [verification results](checks/results.json), and [verification boundaries](VERIFICATION.md).
- [Submission archive](submission.zip), [archive checksum](submission.sha256), and [file manifest](MANIFEST.sha256).

## Reproduce the mathematical and package checks

Install the pinned dependencies from `checks/requirements.txt` and run the checks from this directory.

```sh
python checks/verify.py
python checks/check_package.py
python checks/package.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
```

The classifier uses the Python standard library.

```sh
python checks/classify.py checks/examples/balanced.json --shape all --domain positive
python checks/classify.py checks/examples/algebraic-false-positive.json --shape balanced
```

Input is a JSON array of fifteen probabilities, or an object with a `probabilities` field. Use rational strings such as `"1/15"` for exact input. Coordinate order is given in the paper and `checks/model.py`. Rejections include a violated equality or inequality. Accepted regular points include certified rational survival-factor intervals. Printed logarithmic lengths are approximate. Exact membership does not supply a statistical goodness-of-fit test for noisy empirical frequencies.

## Verification scope

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Lean treats the published quintet maps explicitly and the general history expansion as an arbitrary finite coefficient table with a common exponent support. It proves the invariant criterion for products of d forms, the support-space lower bound, the cross-quintet contrast for the induced parameter triples and the quintet image and fibre theorems. The coalescent history formula, restriction to induced trees and its use to supply these inputs are cited mathematics. Python enumeration and matrix reduction are executable checks.

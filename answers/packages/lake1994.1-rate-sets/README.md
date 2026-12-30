# Paralinear distances under extensive variation in site rates

Averaging rate-conditional paralinear distances preserves additivity with edge-specific continuous-time generators. A finite mixture representation gives the sharp set of possible distances. Pairwise mismatch probabilities can certify a quartet under a conditional frequency bound. On every finite alphabet, smooth unknown rate densities can hide every topology from full patterns even with a common reversible generator and any fixed number of matched moments.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Original question](../../../questions/lake1994.1.json) · [Published corrections](../lake1994.1-paralinear-site-rates/README.md)

## What a rate mixture determines

Each aligned site has one random multiplier for all edge generators. Condition on that multiplier, compute the paralinear length and average. The result is additive. The possible distance vectors must be fitted jointly to the observed frequencies. Full pattern data can still admit incompatible trees, even with smooth rate densities on a nucleotide or protein alphabet. The densities in the construction can differ across candidate trees.

## Using the test and the finite menu

Use Python 3.10 or later. [rates.py](rates.py) tests whether the split `ab|cd` is forced by simultaneous bounds on mismatch probabilities. Supply intervals in order `ab, ac, ad, bc, bd, cd`. The second argument is a justified lower bound on the probability of each state at each leaf conditional on the rate. A negative result leaves the split undecided.

```python
from fractions import Fraction as Q
from rates import certificate, vertices

near, far = (0, Q(1, 100)), (Q(1, 3), Q(1, 2))
assert certificate([near, far, far, far, far, near], Q(1, 5))

menu = [(0,), (1,), (4,)]
assert set(vertices(menu, (1,))) == {(0, 1, 0), (Q(3, 4), 0, Q(1, 4))}
```

For a fixed list of rate classes, `vertices` takes the observation vector for each class and the required mean observation. It adds the probability normalization. The example constrains just the mean rate. Append conditional pair or pattern probabilities to each row and their observed population values to the target. Use rational inputs. The supported columns of an extreme point must be linearly independent, since a linear dependence permits perturbation in either direction. Each feasible positive solution on independent columns is extreme by uniqueness on that support. The implementation enumerates such supports and solves by exact elimination. An empty output means infeasibility on this menu.

`similarity` returns the exact exponential of negative twice the conditional distance from a rational joint matrix. `distance` displays the weighted length numerically. Linear extrema in the averaged distances occur at weight vertices for a fixed menu. Section 3 treats unknown rates and generators. The finite-menu code requires specified columns.

Run `python3 -B check.py` for a [nonstationary quartet](check.py) with differing edge equilibria and a pooled equal-input example with a wrong split.

## Proof map

Lean checks the determinant join and rate averaging, split bounds including integration, the rational example, finite convex representation and the integral application for closed hulls, sharpness and compact inverse stability. It verifies a star product identity, a rare-state moment bound and simultaneous moment-preserving adjustment of linear observation maps with a translated exponential response. The paper derives the hypotheses from tree processes and smooth densities and proves the nonclosed hull case. The probability interpretation, calculus, statistical guarantees and Python implementations are outside the kernel proofs.

[Definitions](lean/RateHull/Defs.lean) use determinants as inputs to `lake`. `compatible` is the image of an observation fiber under the target map. The perturbation theorem `disguise` takes the linear observation and moment maps, the translated exponential response and an admissible neighborhood. In Section 4 the perturbation directions are derivatives of translated bumps.

From `lean/` run `lake build` and `lake env lean scripts/Audit.lean`. The audit covers the library and [Solution](lean/palomar/RateHull/Solution.lean). The [Challenge](lean/palomar/RateHull/Challenge.lean) imports definitions and uses statement placeholders for the independent comparison.

| Declaration in `RateHullChallenge` | Manuscript or source |
|---|---|
| `ratio` | Section 1, conditional distance and corrections |
| `join` | Section 1, conditional distance and corrections |
| `path` | Section 1, conditional distance and corrections |
| `quartet` | Section 3, strict four-point comparison |
| `remove` | Section 1, conditional distance and corrections |
| `increasing` | Section 1, conditional distance and corrections |
| `recovered` | Section 1, conditional distance and corrections |
| `atomic` | Section 3, sharp sets and compact inversion |
| `expectation` | Section 3, sharp sets and compact inversion |
| `sharp` | Section 3, sharp sets and compact inversion |
| `uniform` | Section 3, sharp sets and compact inversion |
| `nonsingular` | Section 4, translated responses and common perturbation size |
| `translated` | Section 4, translated responses and common perturbation size |
| `adjust` | Section 4, translated responses and common perturbation size |
| `common` | Section 4, translated responses and common perturbation size |
| `disguise` | Section 4, matching observations with fixed moments |
| `ambiguity` | Section 4, matching observations with fixed moments |
| `exampleValues` | Section 1, pooled ordering reversal |
| `power` | Section 4, nonzero products at the star |
| `moment` | Section 4, nonzero products at the star |
| `star` | Section 4, nonzero products at the star |
| `cover` | Section 3, net coverage |
| `residual` | Section 3, population discrepancy |
| `productLoss` | Section 2, sufficient split test |
| `noJump` | Section 2, sufficient split test |
| `defect` | Section 2, sufficient split test |
| `defectMean` | Section 2, sufficient split test |
| `offDiagonal` | Section 2, sufficient split test |
| `inclusion` | Section 2, sufficient split test |
| `cross` | Section 2, sufficient split test |
| `average` | Section 2, sufficient split test |
| `lawAverage` | Section 2, sufficient split test |
| `margin` | Section 2, sufficient split test |

# Mutation events and observable sites on a finite coalescent

**Partial answer to `tavare1984.6`.** On the neutral pairwise coalescent, independent Poisson mutations below the root choose sites independently and always change the chosen letter. A matrix recursion gives the joint law of event frequencies and observed strings for finite Markov updates. The root-relative spectrum agrees with the event spectrum exactly when each site is hit at most once. Relabeling events and adding descendant counts within sites gives a total variation bound. For fixed positive rate, convergence of the ranked mean site counts and their total squared mass to finite limits gives a limit law for the deficit, with a Poisson term and independent contributions from high-rate sites.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Algorithm](spectrum.py) · [Checks](check.py) · [Lean statements](lean/palomar/HitSpectrum/Solution.lean)

## Scope

Hobolth, Bladt and Andersen give the joint probability generating function of the neutral unfolded site frequency spectrum under infinite-sites mutation. Each coordinate counts mutations by the number of sampled descendants. [Tavaré, Sections 3, 9 and 10](https://www.columbia.edu/cu/simontavare/STpapers-pdf/T84a.pdf#page=6) · [Hobolth, Bladt and Andersen, Theorem 3.1, equations (44) and (45)](https://arxiv.org/pdf/2101.04941#page=13)

The draft permits a finite set of sites with unequal probabilities and reversions. Each mutation must change the selected letter. The event spectrum counts mutations by descendant size. The observed spectrum counts sites by the number of tips differing from the root letter, omitting both endpoints. The loss is the event total minus the observed total. A repeated site can yield at most one count. On disjoint clades missing a fixed tip, its observed frequency is the sum of the descendant counts.

For fixed $\theta>0$ write $\mu=\theta H_{n-1}$ for the expected number of events. If $\mu^2\sum_j p_j^2$ tends to $\rho<\infty$ and $\mu\max_j p_j$ tends to zero, the loss converges in total variation to a Poisson variable of mean $\rho/2$. Corollary 5 gives the limit when some sites carry appreciable weight. These results address a specific observable in the broader research direction.

## Reproduction

```sh
python3 -B check.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

The exact calculations use Python 3.10 or later. The binary recursion stores a dense matrix indexed by assignments of strings to blocks. Use small samples and short strings.

```python
from fractions import Fraction
from spectrum import agreement, binary, observed

p = (Fraction(1, 3), Fraction(2, 3))
assert agreement(3, 1, p) == Fraction(335, 486)
law = binary(3, 1, p)
assert sum(w for x, w in law.items() if sum(observed(x, 2)) == 2) == Fraction(26, 175)
```

The independent checks integrate tip parity tests, compare the total transform to the geometric product, and compute avoidance of repeated hits by a recursion on unused sites.

## Verification

Lean solves the first-event equations for both transforms and proves the row mass, agreement criterion, disjoint union and loss identities, moment sum estimates, product and single-site bounds, error arithmetic and limiting comparisons. The manuscript derives the stochastic equations and coupling bounds and constructs the limiting independent sum. Python checks the examples by exact arithmetic.

[Challenge](lean/palomar/HitSpectrum/Challenge.lean) contains statement placeholders for the [comparator](lean/palomar/HitSpectrum/comparator.json). The axiom audit covers the library and Solution.

| Declaration in `HitSpectrumChallenge` | Manuscript |
|---|---|
| `equation` | Lemma 1, matrix equation |
| `unwind` | Lemma 1, substitution by rank |
| `invertible` | Lemma 1, invertibility |
| `resolver` | Lemma 1, recursive inverse action |
| `admissible` | Lemma 1, positive denominator |
| `pgf` | Lemma 1, event transform |
| `two` | Lemma 1, pair of tips |
| `comparison` | Theorem 2, maximum principle |
| `nonsingular` | Theorem 2, invertibility |
| `branch` | Theorem 2, epoch kernel |
| `mass` | Theorem 2, row sum |
| `disjointCounts` | Theorem 3, descendant sets |
| `difference` | Theorem 3, count deficit |
| `equality` | Theorem 3, agreement criterion |
| `poissonLoss` | Theorem 4, factorial increments |
| `psiDeriv` | Theorem 4, log factor |
| `upper` | Theorem 4, quadratic upper bound |
| `remainder` | Theorem 4, cubic remainder |
| `lower` | Theorem 4, quadratic lower bound |
| `productLaw` | Theorem 4, product identity |
| `squeeze` | Theorem 4, product bounds |
| `expDiff` | Theorem 4, exponential difference |
| `cubic` | Theorem 4, product error |
| `oneSite` | Theorem 4, masses at zero and one |
| `triples` | Theorem 4, third factorial |
| `tail` | Theorem 4, Poisson tail |
| `eventBound` | Theorem 4, positive excess on an event |
| `exceptional` | Corollary 5, tail intensities |
| `moment` | Theorem 4, time change |
| `variation` | Theorem 4, combined errors |
| `telescoping` | Theorem 3, epoch sums |
| `moments` | Theorem 3, second moments |
| `critical` | Corollary 5, diffuse error |
| `supercritical` | Corollary 5, agreement at high intensity |

# Where linked substitution counts become overdispersed

**Draft resolution of `felsenstein1981.5`.** On a finite species tree under the neutral coalescent with recombination and piecewise constant sizes, let $L$ be a genealogical branch length with mean $\mu$ and variance $V$. Under conditionally independent Poisson substitution with rate $\lambda$, the expected across-site sample variance for a pair is $\lambda\mu+\lambda^2(V-C(\rho))$, where $\rho=4N_e r$. The covariance $C$ of the lengths is completely monotone. For $V>0$ it decreases strictly from $V$ to zero, with a unique crossing at every intermediate fraction. A finite matrix calculation handles discordant clades. Half loss on an initial two-sample tip segment of duration $d$ occurs at a rate asymptotic to $a/d$, where $3\int_0^1 e^{-ay}(1-y)^2\,dy=1/2$.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Branch calculation](branches.py) · [Checks](check.py) · [Lean statements](lean/palomar/BranchNoise/Solution.lean)

## Interpreting the crossing

For two sampled chromosomes in a constant panmictic population, the tree-height covariance in $2N_e$ units is $(\rho+18)/(\rho^2+13\rho+18)$ for $\rho=4N_e r$. Conditional Poisson sampling gives the corresponding count covariance by multiplication by the square of the common rate per unit height. [Simonsen and Churchill (1997), equation (52)](https://doi.org/10.1006/tpbi.1997.1307) · [Hudson (1983), equation (1)](https://doi.org/10.1016/0040-5809(83)90013-8)

At [Felsenstein's proposed scale](https://doi.org/10.1007/BF01734359) $\rho=2$, the equilibrium covariance is $5/12$. For a tip sampled from each of two isolated sister species of the same size, a specified tip has length $t+T$ with ancestral wait $T$. The covariance decreases from $5/12$ to a limit of $3/16$ as isolation time $t$ increases. At complete linkage, sites have a common conditional Poisson mean. A count at one site across replicate genealogies still has variance $\lambda\mu+\lambda^2 V$.

## Calculating a branch

```sh
python3 -m pip install -r requirements.txt
python3 -B check.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

The example evaluates the internal edge grouping A and C on a species tree that groups A and B. A gene tree without that clade contributes zero. The returned half-loss rate is about $0.69731$.

```python
from branches import branch, crossing, moments

epochs = [
    (0.2, dict(A=1, B=1, C=1), dict(A="D", B="D", C="C")),
    (0.5, dict(D=1, C=1), dict(D="P", C="P")),
    (None, dict(P=1), {}),
]
ac = branch(0b101)
print(moments("ABC", epochs, 2, ac))
print(crossing("ABC", epochs, ac))
```

Samples carry population names in order from the least significant bit. Epochs give duration in reference coalescent units, merger rates per pair and the upward population map. The final population lasts forever. A custom reward receives the epoch index and a tuple of population and descendant-mask pairs at one locus. It stops at the marginal gene root. `moments` returns the marginal means and the covariance, allowing different rewards at the two sites. `crossing` uses the same reward and a positive variance. Enumeration grows rapidly with sample size. Nearly deterministic lengths can lose precision when the means are subtracted from the raw product moment.

## Verification

Lean proves the dispersion identities from raw moments, the ancestral first-step solution, the isolated daughter equation and limits, the finite product expansion, the covariance inequalities and their passage to limits, the crossing theorem for continuous curves with decay, and the occupation and segment bounds under their stated hypotheses. The manuscript constructs the coalescent, derives the grid error and drift estimates, and proves analyticity, the generating function limit and the short-duration asymptotic. Numerical values are checked in Python.

[Challenge](lean/palomar/BranchNoise/Challenge.lean) contains statement placeholders for the [comparator](lean/palomar/BranchNoise/comparator.json). The axiom audit covers the library and Solution.

| Declaration in `BranchNoiseChallenge` | Manuscript |
|---|---|
| `firstStep` | Proposition 6, ancestral system |
| `decreasingRoot` | Section 4, equilibrium monotonicity |
| `rootValues` | Section 4, reference values and half loss |
| `ancestral` | Proposition 6, averaging over the split |
| `path` | Proposition 6, daughter probability and differential equation |
| `elapsed` | Proposition 6, dependence on isolation time |
| `isolated` | Proposition 6, initial value and limit |
| `values` | Proposition 6, complete linkage and proposed scale |
| `poisson` | Proposition 1, count moments |
| `scatter` | Proposition 1, sample variance |
| `polar` | Section 3.4, between-branch polarization |
| `shortPoint` | Proposition 7, integrand comparison |
| `quadrature` | Proposition 7, passage to the integral bound |
| `necessary` | Proposition 7, required rate |
| `split` | Lemma 4, section identity |
| `spectrum` | Lemma 4, positive exponential sum |
| `difference` | Theorem 3, closure under differences |
| `shape` | Theorem 3, finite differences and midpoint inequality |
| `limitShape` | Theorem 3, passage to pointwise limits |
| `decrease` | Theorem 3, weak decrease |
| `grid` | Section 3.2, telescoping comparison |
| `productDrift` | Lemma 5, jump product |
| `occupation` | Lemma 5, occupation estimate |
| `decay` | Lemma 5, limit at high rates |
| `positive` | Theorem 3, propagation of a zero |
| `strict` | Theorem 3, strict decrease |
| `crossover` | Theorem 3, existence and uniqueness |
| `degenerate` | Theorem 3, constant length |

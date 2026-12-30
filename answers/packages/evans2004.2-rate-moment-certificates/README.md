# Which rate features does a phylogenetic tripod identify?

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formalization map](docs/FORMALIZATION.md) · [Verification](checks/VERIFICATION.md) · [Local checks](SUBMISSION.md)

**Claimed** for [evans2004.2](../../../questions/evans2004.2.json) in the population model of [Evans and Warnow](https://www.stat.berkeley.edu/users/evans/668.pdf). The binary tripod has a known root, unit sister edges and an unknown internal length `σ > 0`. For `u = 2(1 + σ)` its joint table is equivalent to the ordered transform values at `4, u, 2u, u+4`.

## Full population table

Without additional rate information, a statistic of the law is uniformly identifiable exactly when it is a function of `L(4)` and the indicator that the rate is constant. This holds without a continuity assumption on finite or arbitrary positive laws. The table detects a constant rate by the equality `L(2u) = L(u)²`. In that case it determines both the rate and the edge.

With the first `d` raw moments supplied, a law statistic continuous along mixtures into a Hausdorff space is identified exactly when it factors through these moments and `L(4)`. Continuity here means that adding a vanishing proportion of any other admissible law preserves the limiting value. The characterization holds with finite or arbitrary support, with or without imposing mean one and a second-moment cap `M ≥ 1`.

For arbitrary positive rates the table determines an expectation `E[h(R)]` uniformly over unknown edges exactly when `h(r) = a + b exp(-4r)` on positive rates. With raw moments through degree `d` supplied, replace the constant by any polynomial of degree at most `d`. The same characterization holds for finite positive mixtures and, for `d ≥ 1`, finite mean-one positive mixtures under any second-moment cap `M > 1`.

A statistic depending only on the unknown edge is identified exactly when it is constant within each of `0 < σ < 1`, `σ = 1` and `σ > 1`. This holds without a cap and under mean one with any cap `M > 1`. At `M = 1` and mean one the rate is constant. For every prescribed `σ ≠ 1` a finite law allows an open interval of identical tables by varying the edge and the weights on the same positive support. The construction preserves all supplied moments.

Even if the edge is known, for every `0 < c < 1` some population table allows an interval of inverse arguments `L⁻¹(c)` with the same moments through any prescribed degree. The witnesses have finite positive support, mean one and satisfy any prescribed cap `M > 1`. The table and common moment values depend on the construction.

These results concern uniform identification. Individual data may determine more. Discontinuous law statistics with auxiliary constraints, the largest possible ambiguity for specific data and finite-sample performance are outside the classifications.

## Single-contrast certificates

For finite nonnegative mean-one laws with `E[R²] ≤ M`, the possible exponent distances from one correlation `0 < c < 1` begin at `-log c`. The upper endpoint is `-log(1-M(1-c))/M` when the logarithm has positive argument and is unbounded otherwise. For strictly positive rates and `M > 1` a finite upper endpoint is excluded. Two rates suffice for every feasible value. Requiring `E[R²] = M > 1` excludes the lower endpoint. The optimal local inverse condition on the horizon `T` is `exp(MT)` over the nonnegative class.

The [reference solver](checks/infer.py) uses exact rational enclosures. The moment bound is an input. Other constraints from the joint table can narrow its answer.

```sh
python3 -B checks/infer.py --correlation 4/5 --moment-bound 2 --positive
python3 -B checks/infer.py --correlation 4/5 --moment-bound 2 --error 1/100
```

The mathematical review is AI assisted. Lean, verified Con-Ron and NanoDa check the formal targets. The [verification record](checks/VERIFICATION.md) distinguishes the formal statements from the numerical tests.

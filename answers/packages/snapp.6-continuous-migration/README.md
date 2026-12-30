# Biallelic marker likelihoods under continuous migration

**Claimed** for [snapp.6](../../../questions/snapp.6.json).

A joint count recursion computes the finite-sites likelihood of unlinked biallelic markers under piecewise constant continuous migration, independent admixture pulses and population joins. The ancestral epoch may retain migration. A drift test and Poisson bounds give rational intervals of arbitrarily small width for rational parameters. The count law is normalized and yields likelihoods for variable sites and posterior bounds for a finite set of models.

The neutral structured coalescent has a finite set of populations, finite samples, asymmetric recurrent mutation and piecewise constant rates. In the final constant epoch every population must have a migration path, possibly empty, to positive total mutation. Samples are exchangeable within each population. The joint table can be expensive for large samples from many populations. The result is a likelihood algorithm with a reference implementation, independent of BEAST.

## Compute a likelihood

Run from the package root with Python 3.10 or later.

```sh
python3 -B checks/likelihood.py checks/example.json
```

The [example](checks/example.json) compares isolation and symmetric migration for a specified discordant observation. The [paper](docs/paper.pdf) gives its closed form. The [evaluator](checks/likelihood.py) returns intervals in model order. Its arithmetic uses fractions and its display rounds outward.

Each model lists the periods from sampling toward the past and a final constant root. The population order must be common to the rates, observations and matrices. Each period specifies a duration `time` and a parental assignment at its older end.

| Field | Meaning |
| --- | --- |
| `reset` | Each row gives the rate of setting an allele to zero and the rate of setting it to one. These are the forward substitution rates from one to zero and zero to one, respectively. |
| `coal` | Rate per unordered pair together in a population. |
| `jump` | Backward migration rates, with zero diagonal. Rows name source populations. Omission gives isolation. |
| `parents` | Independent routing probabilities by source row, with each row summing to one. The default is the identity. A deterministic join has identical unit rows for the daughters. |
| `counts` | Each row gives the observed zero and one counts in a population. |
| `variable_only` | Condition on variability across sampled copies at this marker. The default is false. |
| `prior` | Nonnegative model weight. The default is one. Multiple models give posterior intervals if the lower evidence bound is positive. |

Use integers, decimal numbers or quoted fractions. The final epoch uses `reset`, `coal` and optional `jump`. Its lifetime test includes unused names. Give inaccessible names positive total reset and do not route or migrate into them. A failed lifetime test or uncertain denominator produces an error.

The absolute `tolerance` applies to an unconditional count probability before decimal display. Conditioning, multiplication and posterior normalization propagate intervals. Decrease the tolerance if the output is too wide. The optional `digits` controls only the decimal display. Large samples or rates can be costly.

Lean checks labelled counting, the forward substitution generator, SNAPP branch and join coefficients, ancestral convergence and uniqueness under the weighted inequality, epoch and pulse composition, normalization, binomial readout and interval bounds. The paper interprets the genealogy and Poisson construction, derives weights from migration paths, analyses arithmetic costs and solves the example. The Python evaluator is tested separately.

See the [source](docs/paper.tex), [proof correspondence](docs/FORMALIZATION.md), [verification guide](VERIFICATION.md) and [license](LICENSE).

# Certified biallelic likelihoods with migration, selection and admixture

The answer to [snapp.7](../../../questions/snapp.7.json) concerns unlinked samples from a prescribed finite demographic schedule. The [paper](docs/paper.pdf) derives both a deterministic count algorithm and a graph estimator. For a fixed rational schedule the count algorithm attains relative precision in polynomial bit complexity in sample size and requested bits. Population dimension affects the degree. Selection intensity and duration can greatly increase the capacity needed.

## Evaluate a labelled site

Use Python 3.11 or later. The [sample input](examples/two-demes.json) contains recurrent mutation, selection with opposite signs, drift and migration in both directions.

```sh
python3 -B counts.py examples/two-demes.json --bits 20
python3 -B counts.py examples/two-demes.json --polymorphic --counts --bits 16
python3 -B counts.py examples/two-demes.json --cap 10 --bits 40
python3 -B graph_pruning.py examples/two-demes.json --seed 42 --graphs 2000 --polymorphic
```

[The count solver](counts.py) returns outward-rounded dyadic endpoints. Read `[m, e]` as `m * 2**e`. Without an explicit capacity it refines until the requested relative width holds, or detects zero by exact support. With `--cap`, the precision controls time truncation only. The interval includes the error from exceeding capacity. Use `--counts` to include the binomial multiplicities and `--polymorphic` to condition on both alleles occurring anywhere in the sample.

The Python function `relative` returns exact rational endpoints and a refinement log. The function `posterior` takes a list of prior weight and model pairs, common sample sizes in the same order, and independent observations. It encloses each model probability. The inputs may include splits, changes in direction of migration and admixture pulses. Use a positive retention probability under every model with positive weight for conditional data.

### Input conventions

List epochs from youngest to oldest. The keys of `drift` identify populations and the values are pairwise coalescence rates. The migration row `[i, j, rate]` routes a carrier backwards from i to j. The mutation rates are ordered from zero to one, then from one to zero. Positive selection favors one. A pulse row gives parental weights on the older side of the epoch, with identity as the default. The last pulse refers to populations in `root`, which gives oldest frequencies. Concatenate observed bits in `samples` order. The count solver reads JSON decimal numbers as exact rationals and accepts fraction strings for rates, weights, durations and frequencies.

[The graph estimator](graph_pruning.py) uses floating-point event simulation. It integrates root bits on each graph. Conditional sampling uses rational arithmetic for acceptance at the represented root probabilities. The proposal budget applies per accepted draw. For positive retention probability `--max-attempts 0` removes the cap. A failed draw reports an error. Unbiasedness concerns the ideal graph law.

## Evidence

- [Manuscript source](docs/paper.tex) and [mathematical scope](docs/FORMALIZATION.md)
- [Lean proof map](docs/theorem-map.tsv) and [local verification](SUBMISSION.md)
- [Graph checks](checks/verify.py), [recorded results](checks/results.json) and [count checks](checks/verify_counts.py)

David Bryant, Remco Bouckaert, Joseph Felsenstein, Noah A. Rosenberg and Arindam RoyChoudhury posed the question.

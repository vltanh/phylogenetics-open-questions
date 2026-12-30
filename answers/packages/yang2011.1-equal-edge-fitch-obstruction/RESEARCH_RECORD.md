# Research record

## Selection

PR #141 covers the Zhang comb question. The repository also contains work on Herbst, Steel and `gascuel2010.1`. The repository audit found no prior targeted package for the all-alphabet equal-edge comparison in `yang2011.1`.

## Productive route

A cherry sends only a singleton or a two-element Fitch set. The incoming edge determines four root-orbit masses. Combining independent copies conditioned on the root gives a cubic factor in the accuracy gap. Rational positivity certificates for `H_122` and a concavity argument give the 122/123 boundary.
The common rational witness `x=1/12` works for every alphabet >=123.

The formal model uses the canonical equality patterns of all seven vertices. It computes
actual Fitch sets, verifies both entire histogram tables, proves normalization,
and then derives the comparison by algebra. A separately written labelled-child
calculation confirms the same result.

## Finite-height results

- Exact sign criterion for every alphabet and every physical edge probability.
- Sharp alphabet threshold for this complete-tree height.
- A single strictly interior edge parameter for all alphabets above threshold.
- Exact first-witness probabilities and a nonzero large-alphabet deficit with
  an explicit inverse-alphabet error estimate.
- A finite canonical-history certificate, including small alphabets for which
  some equality patterns have zero multiplicity.

## Open extension to greater heights

A recurrence in the infinite-allele, no-collision limit suggests that for each
fixed complete-tree height h>=2 the small-retention gap begins with

```
−(2^(h−1)−1)/(2^h−1) * x^(h+1).
```

The formula was checked symbolically at heights two and three and has a plausible
copy-forest explanation involving a retained terminal cherry. An all-height combinatorial argument, uniform remainder estimate and finite-alphabet coupling bound remain open. Even a varying-parameter counterexample at each height would leave the fixed-alphabet and fixed-parameter limit unresolved.

Herbst, Li and Steel (2019), Corollary 3, gives a limiting baseline inequality. The infinite-alphabet-first recurrence reverses the order of limits in the source question. The [continuation audit](docs/continuation-audit.md) describes why this leaves eventual dominance and the unambiguous-accuracy crossover open.

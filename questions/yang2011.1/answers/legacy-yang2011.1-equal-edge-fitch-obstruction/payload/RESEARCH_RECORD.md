# Research record

## Selection

The initially assigned Zhang comb question was excluded immediately after finding
existing PR #141. Existing Herbst/Steel and gascuel2010.1 work was also excluded.
The all-alphabet equal-edge comparison of `yang2011.1` had no prior targeted
package in the all-ref/all-state audit. The original publisher text was read
before choosing the exact finite-height scope.

## Productive route

A cherry sends only a singleton or a two-element Fitch set. Its four root-orbit
masses were computed exactly after the incoming edge. Combining two copies
produced a cubic factor in the accuracy gap. A focused root/minimum calculation
suggested the boundary 122/123; this numerical clue was replaced completely by
rational positivity certificates for H_122 and an exact concavity argument.
The common rational witness `x=1/12` works for every alphabet >=123.

To avoid treating a recurrence as an assumed model, the formal development was
rebuilt from canonical equality patterns of all seven vertices. It computes
actual Fitch sets, verifies both entire histogram tables, proves normalization,
and then derives the comparison by algebra. A separately written labelled-child
calculation confirms the same result.

## Strengthenings retained

- Exact sign criterion for every alphabet and every physical edge probability.
- Sharp alphabet threshold for this complete-tree height.
- A single strictly interior edge parameter for all alphabets above threshold.
- Exact first-witness probabilities and a nonzero large-alphabet deficit with
  an explicit inverse-alphabet error estimate.
- A finite canonical-history certificate, including small alphabets for which
  some equality patterns have zero multiplicity.

## Approaches not promoted to results

A recurrence in the infinite-allele, no-collision limit suggests that for each
fixed complete-tree height h>=2 the small-retention gap begins with

```
−(2^(h−1)−1)/(2^h−1) * x^(h+1).
```

The formula was checked symbolically at heights two and three and has a plausible
copy-forest explanation involving a retained terminal cherry. A uniform remainder
bound, a complete all-height combinatorial proof, a finite-alphabet coupling
bound, and matching Lean development were not completed. It is an exploratory
continuation lead only: no arbitrary-height counterexample theorem is claimed
in the paper or package. It would still not resolve an infinite-height limit at
fixed alphabet and fixed parameter.

The subsequent exploratory pass considered the unambiguous-accuracy crossover,
fixed-alphabet eventual dominance, and the large-alphabet threshold question.
It found no credible short route to their full resolution. The weak limiting
baseline inequality is already established by Herbst, Li and Steel (2019),
Corollary 3. The infinite-alphabet-first recurrence has a different order of
limits from the source question, and no interchange argument was established.
See [the continuation audit](docs/continuation-audit.md) for precise citations
and the stopping decision. These observations add no new theorem or Lean target.

# Comparing network pseudolikelihoods under quartet dependence

A predictive quartet pseudolikelihood test selects the least retained hybridization budget. With fixed positive conditional concordance factors and arbitrary dependence within each locus, the risk of ever exceeding a budget containing the truth is at most the test level. An explicit add-one penalty controls exclusion of lower budgets. With positive weights the estimate converges almost surely to the least budget whose marginal model contains the truth in its closure.

[Paper](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md) · [Source archive](palomar-source.zip)

## Which count can the data support?

Each quartet contributes its log score at a locus. Normalize the nonnegative weights to sum to one. Predict the next topology from past counts by adding one to each cell, then compare the accumulated predictions with the supremum of the fitted network scores. Return the smallest budget that passes. If all budgets fail, report rejection of the entire tested family.

Comparisons require a global class optimum or a certified upper bound for rejection. Local optimization alone does not certify a hybridization count. Extra events giving the same quartet probabilities need not be identifiable. Even for taxon-disjoint quartets, variance inflation on finite positive species trees can approach the full replication factor. Use one common set of loci with a fixed distribution for each quartet conditional on the past. Estimated gene trees require a model for their reported probabilities. Within a locus the joint distribution may change arbitrarily subject to those marginals.

## Exact comparisons

The [implementation](selection.py) uses integer weights normalized by their total, rational probabilities and integer powers. The tree test uses a product of separate maxima over tree quartet laws. This upper bound is exact for one quartet and conservative for several. The selection routine compares a supplied finite list only. Its result outside the budget range means no tested candidate passed.

```python
from fractions import Fraction as F
from selection import select, tree_test

counts = [(50, 40, 10)]
tree = [(F(1, 2), F(1, 4), F(1, 4))]
hybrid = [(F(1, 2), F(2, 5), F(1, 10))]
assert tree_test(counts, F(1, 20))
assert select(counts, [(0, tree), (1, hybrid)], 1, F(1, 20)) == 1
```

The paper constructs the hybridization using inheritance probability $4/7$. The empirical quartet probabilities match it exactly. At level $1/20$ the test rejects every tree.

## Verification scope

Lean proves the finite weighted-score and stem bounds, conditional likelihood comparison, crossing recursion, selection, multinomial regret bound and exclusion inequality. The paper gives the MSC interpretation, limiting arguments, concentration estimate and continuous-class comparison.

Solís-Lemus and Ané pose the SNaQ selection question. Cai and Ané study network fit. The analysis uses the sequential composite likelihood approach of Nguyen and the Kingman coalescent for the sharp dependence examples.

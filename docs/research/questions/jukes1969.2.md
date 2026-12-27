# Choosing a homology search

`jukes1969.2` · [Jukes and Cantor, Section V](https://doi.org/10.1016/B978-1-4832-3211-9.50009-7) · [Question](../../../questions/jukes1969.2.json)

What matters for a ranking is how likely each observation is under homology relative to unrelated sampling. If different settings strictly reverse that ordering, a single ranking cannot maximize detection at all error budgets in every setting. The [draft](../../../answers/packages/jukes1969.2-calibrated-choice/docs/paper.pdf) proves the criterion and gives an example where the most informative position is unknown.

## When a benchmark supplies operating points

With a fixed menu of reported settings, one can choose a threshold or mix thresholds to maximize coverage within a budget. The [calculation](../../../answers/packages/jukes1969.2-calibrated-choice/README.md) uses the Figure 1b source data from [Buchfink et al.](https://doi.org/10.1038/s41592-021-01101-x). Among the selected menus DIAMOND very-sensitive leads at 0.01 observed false hits per query, DIAMOND ultra-sensitive at one, and BLASTP at ten. The comparison averages family coverage across queries. Changing the labels or the error criterion can change the preferred method.

[Published comparisons](../../../answers/packages/jukes1969.2-homology-benchmarks/README.md) · [Scope](../../../relationships/jukes1969.2--answer--jukes1969.2-calibrated-choice.json)

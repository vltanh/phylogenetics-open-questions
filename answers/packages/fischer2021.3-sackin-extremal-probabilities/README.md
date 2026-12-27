# The probability of minimum Sackin imbalance

Catalogue question fischer2021.3 asks how counts of Sackin-extremal trees affect evolutionary distributions on tree space. On rooted binary trees with a fixed number of taxa, the minimum has different probabilities under uniform labelled PDA sampling and Yule–Harding branching. For eight taxa these probabilities are 1/429 and 1/63. Adding a ninth taxon raises them to 4/715 and 1/24. [Paper](paper.pdf) · [LaTeX](paper.tex) · [Fischer’s original question, final discussion](https://doi.org/10.1007/s00026-021-00539-2)

Write $n=2^k+t$, with $0\le t\le2^k$. The PDA probability is `choose(2^k,t) / Catalan(n−1)`. Fischer's Theorem 7 proves the numerator as a count of ordered trees. The Yule probability is the coefficient at budget $t$ computed by summing products of the two daughter-clade probabilities over all budget allocations and dividing by $n-1$. All minimizing shapes have the same sum of leaf depths. They can carry distinct individual Yule probabilities.

## Statement audit

The sole numbered theorem of the paper is Theorem 1. It is exactly `SackinProbabilities.minimum_probabilities` in the [Lean source](SackinProbabilities.lean). The formal sample spaces count internal nodes, one fewer than the leaf count.

| Lean declaration | Hypotheses and scope | Conclusion |
| --- | --- | --- |
| `minimum_iff`, `minimumEvent_eq` | Every integer $k\ge1$, $0\le t\le2^k$, every plane tree on $2^k+t$ leaves | Minimization against **every** binary tree of the same size is equivalent to all leaves lying at depths $k,k+1$. Filtering the full size class gives exactly the layer constructed by budget splits. |
| `layer_card` | Every nonnegative $k,t$, including excessive budgets | The layer contains `choose(2^k,t)` plane trees. |
| `labelled_layer` | Every nonnegative $k,t$, $n=2^k+t$ | The sum of the numbers of canonical least-label-first assignments on trees in the layer equals its plane count times $n!/2^{n-1}$. |
| `yule_normalized`, `yule_layer` | Every nonnegative internal-node count, or every nonnegative $k,t$, respectively | Ordered Yule root-split probabilities sum to one on each entire size class. Their sum on a layer equals the stated budget convolution. |
| `pda_minimum`, `yule_minimum`, `minimum_probabilities` | Every integer $k\ge1$ and $0\le t\le2^k$ | The actual uniform unordered labelled topology probability and the normalized Yule probability of the global minimum event equal the two expressions in Theorem 1. |

Further modules check the maximum and the dependence on taxon count.

| Lean declaration | Hypotheses and conclusion |
| --- | --- |
| [`maximum_probabilities`](Caterpillars.lean) | For every $n=m+2$, $m≥0$, the actual global maximum event has labelled PDA mass $2^m/\mathrm{Cat}_{m+1}$ and Yule mass $2^m/(m+1)!$. The sharp upper bound and equality characterization as a caterpillar are also proved. |
| [`pda_fraction_rate`](PDARate.lean) | For every integer budget sequence $0≤t(k)≤2^k$ with $t(k)/2^k→α$, the log PDA minimum probability per baseline slot converges to $H(α)-(1+α)\log4$. Endpoints are included. `binomial_entropy_bounds` and `pda_log_error` quantify the finite approximation. |
| [`finite_block_bounds`, `attachment_ratio`, `dyadic_yule_rate`](RateBounds.lean) | For every bottom height $h$, number of additional levels $j$ and budget $t$, the coefficients obtained by independent bottom-block convolution bracket the Yule probability after applying the two attachment denominators. The denominator ratio is at most $3^{2^j-1}$. On the complete-tree subsequence the normalized log probability converges to the paper’s convergent series. |
| [`Arrangements.individual_extrema`](Arrangements.lean) | For every permissible budget and every minimum plane topology, the constructed even placement has Yule probability at most that topology’s probability, which is at most the probability of the clustered prefix. For every slot pattern, `Arrangements.individual_ties` gives both equality conditions. In each row, a maximizing pattern has at most one block partly filled, and a minimizing pattern has all counts within one of each other. The proof identifies all minimum trees with actual slot patterns. [Level comparison inequalities](LevelBounds.lean) |
| [`yule_fraction_rate`, `rate_modulus`, `rate_concave`](YuleRate.lean) | For each $α∈[0,1]$, every budget sequence with $t(k)/2^k→α$ has the same normalized Yule log probability limit. The rate is concave and continuous. Subtracting the binary entropy gives a function with Lipschitz constant $\log 4$. The endpoint identities and the average-probability ratio for adjacent budgets are also checked. |
| [`BlockRates.coefficient_variational_limit`, `BlockRates.cost_width`](BlockVariational.lean) | For every bottom height $h$, every $α∈[0,1]$ and every sequence with $0≤t(j)≤2^{h+j}$ and $t(j)/2^{h+j}→α$, the normalized log coefficient converges to the maximum of the paper's finite entropy optimization. This maximum is attained. The Yule rate lies between that maximum less the two respective attachment tails, whose difference is at most $2^{-h}\log3$. |
| [`labelled_yule_probability`, `labelled_yule_normalized`](LabelledYule.lean) | For every unordered labelled topology on $n$ leaves, its recursively sampled Yule probability equals its canonically oriented plane probability times $2^{n-1}/n!$. The weights sum to one on each entire labelled size class. |
| [`one_leaf_probabilities`, `table_work_bound`, `table_live_entries`](TableWork.lean) | Both actual probabilities equal one at one taxon. Computing every row through $q=2^k$ visits at most $8q^2$ convolution entries including the initialization. Computing the row of length $2q+1$ needs just its own cells and the $q+1$ previous cells. |

## Reproduction

The package uses Lean 4.19.0 and the sibling [depth index](../fischer2021.2-sackin-depth-indices) and [PDA](../fischer2023-balance.22-pda-colless) packages. From this directory run

```sh
lake exe cache get
lake build
python3 verify.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

The [checker](verify.py) independently splits uniformly chosen leaves to obtain the exact Yule law through ten taxa and enumerates canonical unordered labelled trees through eight taxa. It finds extrema by computing every score. It also checks each unordered labelled Yule weight against the independently grown law. On sixteen slots it tests both directions of both equality criteria and sums the mass of all 65,536 placements.

# Which component skeletons dominate the reticulation-visible count?

[Chang and Fuchs, Section 5](https://doi.org/10.1007/s11538-024-01309-w) ask which terms of their equation (3) control the sum over all reticulation counts. The sum weights each possibly multifurcating component graph by the number of one-component reconstructions. A count of unweighted skeletons at a fixed degree profile answers a different question. The [archived formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-combinatorics/chang2024/questions.toml#L11) specifies the intended component-graph approach.

## Weighted enumeration

Write $\delta=n-1-\kappa$ with $\kappa$ the reticulation count in the normalized skeleton. [Pons Viver, Corollary 7.5 and Theorems 7.6 and 11.1](https://arxiv.org/abs/2611.32460v1) give a positive lower bound on the maximal-skeleton fraction, a uniform exponential tail for $\delta$ and the growth rate of the total. The [preprint entry](../../../answers/answer--chang2024.2-weighted-skeleton.json) has [partial scope](../../../relationships/chang2024.2--answer--chang2024.2-weighted-skeleton.json).

## Draft resolution

The [draft](../../../answers/packages/chang2024.2-skeleton-law/docs/paper.pdf) derives a Poisson law for $\delta$ and a multiplicative equivalent in terms of a scalar polynomial recurrence. The comparison sequence uses a single algebraic series and no component graph enumeration. The constant factors are explicit integrals. An elementary asymptotic expansion of the comparison sequence is outside the [claim](../../../relationships/chang2024.2--answer--chang2024.2-skeleton-law.json).

The [proof map](../../../answers/packages/chang2024.2-skeleton-law/README.md) distinguishes the conditional transfer theorem in Lean from its analytic and combinatorial inputs. The [finite checks](../../../answers/packages/chang2024.2-skeleton-law/check.py) compare matched-word sums with the recurrence and Table 1 of the preprint.

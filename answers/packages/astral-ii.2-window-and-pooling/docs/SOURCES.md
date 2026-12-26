# Sources for the short-window and pooling comparisons

## The estimation problem

[Mirarab and Warnow, ASTRAL-II](https://doi.org/10.1093/bioinformatics/btv234), Section 7, p. i52, ask about shorter gene sequence alignments and within-gene recombination in coalescent-based species-tree estimation. Section 2, Theorem 1 concerns input trees from the multispecies coalescent (MSC). Section 3.2 enlarges the allowed split pool while retaining input bipartitions. Section 3.3 ignores unresolved quartets in the score. This distinction motivates the comparison between abstaining and making a random call when all counts vanish.

[Lanier and Knowles](https://doi.org/10.1093/sysbio/syr128) examine recombination and incomplete lineage sorting by simulation. [Zhu, Flouri, and Yang](https://doi.org/10.1111/mec.16433) study model mismatch in Bayesian analyses. The hard-call calculation in the [paper](paper.pdf) uses specified emissions, known segment boundaries and a local species-tree signal. It gives no empirical ranking of inference software.

## The anchor analysis

[Hill and Roch](https://doi.org/10.1089/cmb.2022.0265), Section 1.3, use a unit interval, equally spaced sites, independent Jukes–Cantor evolution conditional on the graph and uniform breakpoint marks at population-specific rates. Their Section 3 applies four-point to empirical mismatch fractions. In the proof of Corollary 1 they construct a strict inequality of limiting quartet probabilities to obtain (31). This permits fixing the species tree and rates before taking the site count sufficiently large. The anchor analysis takes a deterministic subset of the same site grid. Its marked-event estimate integrates along the unconditional marginal ancestry. It requires no inference of breakpoints.

[Allman, Degnan, and Rhodes](https://doi.org/10.1007/s00285-010-0355-7), Section 4.1, p. 842, give the MSC quartet frequencies for the balanced and caterpillar species trees. Their expressions yield the true-minus-rival margin $1-e^{-s}$ for the unrooted internal length $s$.

[Atteson](https://doi.org/10.1007/PL00008277), Theorem 4, p. 275, gives neighbor-joining recovery when the maximum distance error is less than half the shortest edge of a binary tree metric. The clocklike Jukes–Cantor transformation in Section 2 of the paper supplies that metric. [Mirarab et al., ASTRAL](https://doi.org/10.1093/bioinformatics/btu462), Section 2, Theorem 2, use strict quartet modes together with a positive probability of observing the entire species topology. The window bound permits replacing their exact input trees by estimated trees with sufficiently small error.

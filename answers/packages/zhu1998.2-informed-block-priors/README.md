# Informed matrix and block priors for Zhu's Bayes aligner

[Zhu’s question](../../../questions/zhu1998.2.json) asks whether informed priors can improve the alignment method between its uniform-prior and fixed-parameter extremes. This draft uses independent reference cases to learn a Dirichlet predictive prior over the original joint matrix and block-count grid. It integrates soft training likelihoods without observing matrix labels, and factors by block when every reference block count is known.

A complete binary example holds the likelihood fixed and strictly improves both the expected whole-matching error and matched-pair Brier risk over the uniform grid and every fixed matrix and block setting. These are conditional risks under the specified reference and target model. The original structural-neighbor coverage comparison used VAST. Biological replication with an informed prior and held-out protein families remains open. [Zhu et al., §2.2, §4.1, Fig. 1 and p. 36](https://doi.org/10.1093/bioinformatics/14.1.25).

- [Manuscript PDF](docs/paper.pdf) and [TeX source](docs/paper.tex).
- [Exact rational reference code](checks/informed_block_priors.py) and [enumeration checks](checks/verify.py). Use Python 3.10 or later and the standard library. The learner accepts a positive Dirichlet shape for every class in the finite grid and a table of nonnegative reference likelihoods. Its predictive weights can be used in the original forward and backward recurrences.
- [Draft Lean project](lean/) and [standalone Palomar sources](lean/palomar/InformedBlockPriors/). Eight proofs remain unfinished. They cover the recurrence, exact training weights, block factorization, predictive loss identities, and the strict finite example. Lean compilation was deferred.

Zhu, Liu and Lawrence proposed the question and supplied the original alignment likelihood and block prior. Codex derived the finite training and risk calculations and wrote the manuscript, checks, and Lean draft under vltanh's research direction.

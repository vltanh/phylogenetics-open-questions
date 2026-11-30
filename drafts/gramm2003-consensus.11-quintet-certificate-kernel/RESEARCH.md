# Selection and source audit

Selected the 2003 theoretical question after inspecting the complete questions.tsv Git blob and checking existing drafts, all-state PR search, repository code search, and branch search for this ID. No existing branch, PR or code hit for gramm2003-consensus.11 appeared immediately before reserving this branch. Nearby gramm2003-consensus.10 is a distinct core-insertion question; gramm2001.1 concerns approximation, not this kernel question.

Original: Gramm, Fixed-Parameter Algorithms for the Consensus Analysis of Genomic Data, dissertation, 2003, §6.7 question 3, p.106, https://d-nb.info/973911271/34 . The original asks whether a practically relevant kernel exists; this package answers the precise formal kernelization question and provides safe implementable preprocessing. Practical performance beyond the included regression checks remains empirical.

Prior results: Berry et al., Quartet Cleaning: Improved Algorithms and Simulations, ESA 1999, 313–324, gives polynomial exact global cleaning below (n−3)/2 errors. Wu, You, Lin (2006), https://doi.org/10.1016/j.ipl.2006.05.013, confirms and extends to O(n) errors; hence the kernel size is already a consequence of known results. Gramm and Niedermeier (2003), https://doi.org/10.1016/S0022-0000(03)00077-1, give FPT conflict-quintet branching. See also Chang, Lin, Rossmanith, New Fixed-Parameter Algorithms for the Minimum Quartet Inconsistency Problem, 2008, and Lin's recent logarithm-free subexponential algorithm, https://arxiv.org/abs/2611.01569 (not needed for correctness).

Searches: "minimum quartet inconsistency kernelization kernel polynomial", "minimum quartet inconsistency O(n) quartet errors", "Gramm problem kernel MQI", "global edge cleaning quartet". We found no exact match for the resolution-specific vote test. Absence in these searches is not a proof of novelty; no priority claim is made.

Other old candidates were excluded when concurrent PR/branch checks showed active work (Farach .1, Yule .2/.3, Leclerc .4); hard approximation problems were not marked Claimed. Only this directory is changed in this PR. The catalogue row is left unchanged pending maintainer review.

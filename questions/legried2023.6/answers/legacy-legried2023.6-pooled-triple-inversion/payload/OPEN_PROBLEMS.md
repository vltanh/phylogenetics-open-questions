# Scope checkpoint

## Established in this package

The actual independent count-law model on rooted species triples has a verified exact pooled frequency formula for arbitrary weighted ancestral genealogy laws with finite third moment. Its ancestral degeneracy is characterized exactly. For known birth/loss rates and known first three weighted ancestral moments, the count-law moments yield a verified closed time inverse and uniqueness, including critical rates and feasible-range endpoints.

## Still open here

1. **Original `legried2023.5`: uniformly sampled genes.** Uniform within-family sampling and all-species survival conditioning change the weights. The pooled ratio of expected topology counts is not the expected within-family ratio. The present inverse cannot be substituted into that observation model. A preliminary finite numerical screen did not establish a counterexample or a uniqueness theorem; it is not evidence of either outcome.
2. **Full `legried2023.6`: unrooted quartet spectrum and broader ASTRAL-multi analysis.** The present formalization is for rooted triples. A quartet extension needs an explicit all-copy quartet genealogy/count bridge for both rooted species-tree shapes. No quartet formula is claimed or imported as a theorem in this package.
3. **Unknown nuisance parameters and error.** The inverse requires known rates and weighted ancestral moments. Joint identifiability of these inputs, robustness to gene-tree estimation error, and finite-sample uncertainty are not proved.
4. **Continuous-time construction and executable numerics.** The published GDL count distribution is the formal starting point. A CTMC construction, verified floating-point evaluator, and operation-count theorem are not included.

## Literature assessment

The 2021 ASTRAL-multi paper already contains consistency and expected-count gap arguments, including a caterpillar cancellation based on second moments. Those are precursors, not novel claims here. The 2025 CASTLES-Pro paper uses gene-tree branch lengths and estimates substitution lengths; it does not supply the topology-only pooled inverse stated here. This assessment is not a claim of an exhaustive prior-art search.

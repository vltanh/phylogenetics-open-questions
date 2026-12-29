# Exact numerical and combinatorial checks

[Verification](../VERIFICATION.md) gives the commands. The calculations use Python fractions.

## Tree restriction

[verify.py](verify.py) generates rooted binary trees on labelled samples. It evaluates the occupancy algorithm against explicit enumeration of representative choices followed by leaf deletion, suppression of unary vertices and depth calculation on the resulting trees. Profiles cover unequal sampling, overlapping clades and zero individual probabilities. The product test compares the optimized calculation with direct multiplication of the remaining factors. The script checks the affine witness and expands the conditional risk decomposition on finite distributions. [Expected output](results.json) records its reproducible diagnostics.

## Population obstruction

[verify_coalescent.py](verify_coalescent.py) enumerates merger histories on labelled lineages with uniform choice of the merging pair. For the duplicated sample it computes the full restricted topology law for each representative independently and compares the average matrix to ordinary STAR. It computes the raw distances directly from the unpruned trees. The probabilities are polynomial of degree at most four in x and at most one in u. The rational grid determines the polynomial identities by interpolation, including the survival endpoints.

For larger samples the script solves the pure-death rate equations in powers of x. With rate λₖ = k(k−1)/2 the entering-count masses obey p′ₖ = λₖ₊₁pₖ₊₁ − λₖpₖ. The integration constants enforce the initial count. Given the surviving A count, a tagged A lineage suffices by exchangeability. Exact conditional enumeration checks the failure bound and the positive depth gap.

## Weights and output rules

[verify_weighting.py](verify_weighting.py) constructs ordinary and unequal-sampling matrix laws by explicit restriction, with nonuniform representative choices. It evaluates the weighted risk, optimal share, probability of a wrong or tied comparison and the one-sided bound by summing the joint law. It compares distributions of UPGMA output from ordinary and sampled matrices. The input checks exercise quoted labels, deep binary trees, missing species, invalid weights and zero-probability choices.

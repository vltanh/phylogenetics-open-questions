# How long an alignment does maximum likelihood need?

[Tandy Warnow](https://doi.org/10.1007/978-1-4471-5298-9_6) asked whether maximum likelihood is absolute fast converging. For binary Jukes–Cantor trees the answer is yes. A polynomial number of sites suffices uniformly for true lengths bounded above and away from zero. The likelihood search needs neither endpoint and may optimize over all positive real lengths.

On each side of a split, pairs of nearby leaves form a connected graph. If a competing tree misses the split then it disagrees on a quartet formed from two such pairs. A determinant comparison detects this disagreement even if the pairs are far apart. A finite cover obtained by rounding transition rows bounds the continuous likelihood supremum.

A real multifurcation changes the conclusion. Exact maximization can force a false split. The strict consensus of near-optimal trees recovers every sufficiently long split without making false calls with high probability. For a fixed number of leaves at least four, a deterministic log-likelihood tolerance works at every positive finite tree exactly when it diverges but is sublinear in the number of sites.

[Paper](../../../answers/packages/warnow2013.12-continuous-likelihood/docs/paper.pdf) · [Source and checks](../../../answers/packages/warnow2013.12-continuous-likelihood/README.md) · [Source audit](../../../answers/packages/warnow2013.12-continuous-likelihood/SOURCE_AUDIT.md) · [Lean statements](../../../answers/packages/warnow2013.12-continuous-likelihood/CLAIM_MAP.md)

The [standalone package](https://github.com/vltanh/phylogenetics-open-questions/tree/5a7903db8e1f9cd72af3bd45d2cdfe3f446d975f) has project path `lean`. Its [comparator](https://github.com/vltanh/phylogenetics-open-questions/blob/5a7903db8e1f9cd72af3bd45d2cdfe3f446d975f/lean/palomar/ContinuousLikelihood/comparator.json) sits beside the Challenge, Solution and formalization metadata.

# Source and model choices for pardi2015.2

[Recommendation 3](https://doi.org/10.1371/journal.pcbi.1004135) concerns a search over indistinguishability classes. A class is represented here by its exact display **set**. Sets have a direct score for missing observations and extra predictions. A likelihood would require additional information about the distribution of trees.

NELP tests equality of weighted path totals between common endpoints. A [mixed class](https://github.com/vltanh/phylogenetics-open-questions/blob/9718f18360344e29244d8cf3b94a25ce0728b6eb/answers/packages/pardi2015.1-two-taxon-reduction/docs/paper.pdf) contains both a NELP realization and a smaller one with a collision. The [size bound](https://github.com/vltanh/phylogenetics-open-questions/blob/1dd0c8aec63cdd2615af1fc3e75e862337aa4fe4/answers/packages/pardi2015.1-open-separation/docs/paper.pdf) explains why NELP cannot serve as the only filter when selecting a smallest representative.

The selected network minimizes vertex count, then its option word. The word uses the fixed taxon order. Isomorphic input trees, different input orderings and repeated observations produce the same set of codes. The construction makes no invariance claim under a change of taxon order.

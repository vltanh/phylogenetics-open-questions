# The mixing question and its scope

## What the source asks

[Štefankovič and Vigoda, Section 4, p. 1210](https://www.cs.rochester.edu/~stefanko/Publications-new/J24.pdf#page=17) ask about rapid NNI mixing in their single-tree regime and about the existence of a setting with slow NNI and rapid SPR mixing. The sitewise mixture answers the existence question. It leaves the first question open. The [journal article](https://doi.org/10.1137/100790550) and [preprint](https://arxiv.org/abs/1003.5964) use the same cut and conditional reattachment idea.

The profile notation on pp. 1196–1197 needs care. A supremum of log likelihoods can be negative. Equation (2.19) and Section 3.1 use the likelihood as a nonnegative weight. The profile target here normalizes the exponential of the optimized log likelihood. The posterior integrates likelihood under a branch prior with uniform weights on topologies. The chain makes one transition per cut and reattachment, including a possible return to its starting state.

## Related results

* [Mossel and Vigoda, Theorem 7](https://doi.org/10.1214/105051600000000538) give slow mixing examples for which SPR is itself slow. [Štefankovič and Vigoda, Section 9](https://doi.org/10.1089/cmb.2006.0126) treat branch heterogeneity on a common generating topology.
* In the single-tree case, Theorem 1.1 of the 2011 paper gives rapid mixing for the heat bath. Its weighted cut analysis suggests how to select the split frequencies. [Urheim, Ford and St. John, Theorem 2](https://stjohn.github.io/research/hillClimbing.pdf) use a related SPR repair for compatible characters defining a unique tree. The mixture here has incompatible splits. The repair estimates probabilities even for patterns requiring many changes.
* [Whidden and Matsen](https://doi.org/10.1093/sysbio/syv006) study empirical exploration of tree space. [Gao et al., Figure 4](https://doi.org/10.1073/pnas.2510938123) show peaks connected by SPR with lower densities along an NNI path. A path comparison of that kind does not control the mixing time from every tree.
* The [project record](https://github.com/vltanh/phylogenetics-open-questions/pull/1700) describes the five-taxon mixture and the comb. [Single-source five-taxon mixing](https://github.com/vltanh/phylogenetics-open-questions/pull/1705) and [heterogeneous lengths on a common topology](https://github.com/vltanh/phylogenetics-open-questions/pull/1311) concern different sampling laws.

## Search limits

The priority search through 1 January 2027 covered the authors' papers, arXiv, bioRxiv, Europe PMC, Crossref, DataCite, Zenodo, Hexagon, GitHub, Palomar, MathOverflow and theses. Search terms combined phylogenetic mixing, posterior peaks, NNI, SPR, heat baths and the authors' names. Citation searches included [OpenAlex](https://api.openalex.org/works?filter=cites%3AW2017223976), [OpenCitations](https://api.opencitations.net/index/v2/citations/doi:10.1137/100790550) and Semantic Scholar. No independent proof of the common-target separation was identified. Index coverage is incomplete and some secondary citation queries were rate limited. The author-hosted journal text supplies the original question. The parsimony comparison uses the authors' manuscript.

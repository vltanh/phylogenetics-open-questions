# Comparing tree likelihoods directly from unaligned sequences

The final paragraph of the 1991 paper asks whether its likelihood framework can support inference of trees from unaligned sequences. Both the data entering the fit and the operation used to choose a topology matter. [Thorne, Kishino and Felsenstein, p. 124](https://pages.stat.wisc.edu/~larget/phylogeny/Thorne-Kishino-Felsenstein-JME-1991.pdf#page=11)

Thorne and Kishino (1992) estimated evolutionary distances pairwise from alignments integrated under a probabilistic model and then constructed a distance tree. Lunter et al. subsequently evaluated the joint likelihood of the unaligned strings at all the leaves of a given tree. Section 4 sums all compatible TKF91 histories, including unobserved ancestral sequence information. For k leaves with positive sequence lengths of geometric mean L, the paper gives O(2ᵏLᵏ) time per evaluation. Each topology can be scored at its fitted branch lengths and process parameters. This is expensive with many leaves. [Thorne and Kishino, pp. 1148–1162](https://doi.org/10.1093/oxfordjournals.molbev.a040783) · [Lunter et al., §§2–4](https://doi.org/10.1089/106652703322756122)

Section 5 compares all three unrooted topologies on four globins. For each topology the authors fit the five edge lengths and insertion rate, tying the deletion rate to the empirical mean sequence length. The two human hemoglobins group together in the best fit. Figure 3 reports the three likelihoods and parameter estimates. Only after comparing trees did they produce the alignment in Table 2. The example uses numerical maximization and cuts the dynamic-programming table for speed. The exact sum is the mathematical criterion. No guarantee of finding a global continuous optimum is needed for the original request for an inference technique. [Lunter et al., pp. 875–876](https://doi.org/10.1089/106652703322756122)

The catalogue package for [PR 158](https://github.com/vltanh/phylogenetics-open-questions/pull/158) concerns alternating maximization for a *pair*. [PR 421](https://github.com/vltanh/phylogenetics-open-questions/pull/421) profiles indel parameters. Neither supplies the multiple-sequence result.

## Attribution

Gerton Lunter, István Miklós, Yun S. Song and Jotun Hein are responsible for the full-tree algorithm and quartet analysis. Jeffrey Thorne and Hirohisa Kishino developed the earlier distance method. OpenAI Codex traced both approaches for the Formal Phylogenetics catalogue.

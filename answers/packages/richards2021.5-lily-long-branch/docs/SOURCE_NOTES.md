# Primary-source conventions and novelty screen

Access/review date: 29 November 2026.

## Motivating question

`questions.tsv`, row `richards2021.5`, asks for criteria under which clock violation makes the limiting MAP tree from Lily-Q or an assembly procedure differ from the truth. The present claim is a sufficient criterion for Lily-Q's own quartet output. Arbitrary larger-tree assemblers are outside it.

## Published model and version distinction

- Andrew Richards and Laura Kubatko (2021), *Bayesian-Weighted Triplet and Quartet Methods for Species Tree Inference*, Bulletin of Mathematical Biology 83:93. [DOI](https://doi.org/10.1007/s11538-021-00918-z); [publisher appendix](https://link.springer.com/article/10.1007/s11538-021-00918-z).
- Andrew Richards (2021), *New Species Tree Inference Methods Under the Multispecies Coalescent Model*, Ohio State dissertation. [Primary record](https://rave.ohiolink.edu/etdc/view?acc_num=osu1618507147603501). Printed pp.78–81 supply the actual time prior, empirical-beta recipe, topology priors and rooted-to-unrooted sum. Appendix D, pp.164–167, supplies the prior integration. The open criterion is discussed on pp.109–110.

The published/companion-thesis model uses independent waits of rates `4β,3β,2β`. Balanced roots average the two first-cherry orders. Three balanced topologies have prior 1/9 each and twelve caterpillars 1/18 each. The score integrates **each site law first** and then forms its multinomial alignment likelihood. It is not a shared-age alignment marginal likelihood.

The earlier [arXiv manuscript](https://arxiv.org/abs/2010.06063) used an exponential root age and conditional internal-age prior. The archived `OldFiles/LilyQ.cpp` in [the authors' repository](https://github.com/richards-1227/Lily), inspected at tree `584a7dcbb6e5f4f0bf3c4fc3f34b9afa9dee3b7f`, also represented that earlier convention. Those files do not define the theorem's prior. No full pipeline validation or statement about a released executable is claimed.

## Printed ambiguities handled explicitly

1. The node-age recipe for the caterpillar empirical beta uses the average of the **three largest** distances as the root-age estimate. Printed equation (4.3) repeats the third ordered distance in the final sum and therefore uses four values. The package defines and proves the beta bounds for both readings; the exact moderate example passes both.
2. Some conditional appendix denominators of the form `(1+2αθ)` appear as `(2+αθ)` after integration. Other expanded expressions also have apparent transcription issues. The candidate table is defined by the stated stochastic integral, not by declaring all those expansions correct. The exact check constructs it directly from labeled-gene partitions and exponential resolvents.
3. Source units give pair correlation `exp(-αθτ)/(1+αθ)`. With pair coalescence rate one and our per-lineage spectral rate, this is `exp(-2ντ)/(1+2ν)`. Hence `2ν=αθ`; θ=.003 and α=4/3 mean ν=.002. The moderate witness uses that value in both truth and inference. `R` is an added spectral duration, not a divergence age.

## Related primary work

Richards and Kubatko (2022), *Site pattern probabilities under the multispecies coalescent and a relaxed molecular clock: Theory and applications*, Journal of Theoretical Biology 542:111078, [DOI](https://doi.org/10.1016/j.jtbi.2022.111078), derives relaxed-clock probabilities and studies sensitivity. The 2021 source already recognizes the clock-violation problem. Those observations and the classical possibility of long-branch attraction are prior work, not this package's novelty claim.

The new claim is the first-cherry expansion with an explicit uniform remainder, its resulting strict wrong-topology criterion for the **actual empirical-beta and grouped-root** published score, and the universal family for every positive quartet baseline. A targeted repository and primary-literature screen found no matching theorem. This is not an exhaustive novelty certification. See the coordinator's [SELECTION.md](SELECTION.md).

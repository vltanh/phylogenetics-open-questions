# Site-based inference: selection and scope

This research batch starts from theoretical questions whose catalogue status was
`open`, with no claimed draft, in the checkout used for selection. It follows the
directory layout of `drafts/fischer2025-perfect.3-fixing-taxon-extremum`. The papers are
research drafts; formal verification establishes their stated mathematical
claims, not novelty, biological applicability beyond their hypotheses, or peer
review. Each package records its verification status separately.

## Priority order

| Priority | Question | Reason to tackle it | Result pursued | Remaining scope |
| --- | --- | --- | --- | --- |
| 1 | `svdquartets.1` (2014) | The oldest selected question; a sampling lower bound constrains every estimator. | An explicit finite minimax error bound for iid uniformly sampled exact quartets, using an actual family of binary phylogenetic hierarchies and a target fixed before sampling. | Adaptive sampling, sequence-estimation errors, and practical reconstruction guarantees are different questions. |
| 2 | `allman2019.1` (2019) | A replacement for reversibility could cover an entire class of substitution models. | Transported-law variance contraction, Gram-matrix ordering, arbitrary integrable mixtures, and strict determinant/log-det ordering without stationarity or reversibility. | A complete formal CTMC/MSC generative bridge and arbitrary lineage-specific heterotachy remain outside the theorem. |
| 3 | `long2019.3` (2019) | A precise obstruction can delimit what spectral scores can certify. | Exact invariance of quartet rank-distance summaries under taxon-specific state recoding, including finite alignments, with quantitative distance from a Gram-pair class. | This does not prove a uniform wrong-split separation margin for a nondegenerate MSC parameter class. |

The three questions were developed in parallel, one owner per question. The
formal statements, manuscripts, exact computational checks, and Palomar files
are kept together in their respective directories.

## Routes examined and set aside

### General site-pattern formulae (`smrt.2`)

DeGiorgio and Degnan's 2010 paper gives an analytical three-taxon CFN
distribution and studies JC/GTR settings in simulations
([DOI](https://doi.org/10.1093/molbev/msp250)). Subsequent quartet work already
provides important generalizations, including
[Chifman and Kubatko (2015)](https://doi.org/10.1016/j.jtbi.2015.03.006) and
[Richards and Kubatko (2022)](https://doi.org/10.1016/j.jtbi.2022.111078).
A general finite-state CTMC/structured-coalescent recursion was considered,
but no new substantive theorem was established beyond existing integration
frameworks. The effort moved to the specific reversibility question instead.
New tractable general-state or larger-taxon formulae and corresponding inference
guarantees remain unproved in this batch; `smrt.2` is unchanged.

### A three-taxon comparison of multilocus estimators (`wascher2021.5`)

The tempting three-taxon advantage of ideal coalescence-time methods is already
established by [Roch (2013)](https://psb.stanford.edu/psb-online/proceedings/psb13/roch.pdf).
We do not present it as a new solution. The broader comparison under gene-tree
estimation error and more taxa remains open in this batch. Work returned to the
quartet sampling question.

### Universal decisiveness versus a fixed target

Random hypergraph results already imply important quartet coverage thresholds;
see [Groot Koerkamp and Živný (2021)](https://doi.org/10.1016/j.tcs.2021.06.022).
Those statements concern whether a sampled set distinguishes all possible
trees. The sampling package instead quantifies over an arbitrary randomized
decoder and then produces a single target before the random queries are drawn.
The explicit finite risk inequality is the contribution offered for review.
[Arvanitakis et al. (2026), Appendix E](https://arxiv.org/html/2604.17461v1)
gives a related cubic lower bound for nonadaptive queries; its linear sampling
theorem concerns approximation in quartet distance, not exact recovery.

## Prior work and claim boundaries

The log-det manuscript credits
[Allman, Long, and Rhodes (2019)](https://doi.org/10.1137/18M1194134), including
their determinant comparison lemma. The new scope pursued is coherent
nonstationary Markov transport through the mixture argument. Generic
identifiability and exchangeability results in
[Allman, Long, and Rhodes (2024)](https://doi.org/10.1137/23M1558872) are discussed
separately.

The spectral manuscript credits
[Long and Kubatko (2021)](https://doi.org/10.3389/fgene.2021.664357) for the
existing distinction between rank varieties and phylogenetic model sets and
for existing rank-based hypothesis tests. It offers explicit invariances and
quantitative certificates, and does not claim to have discovered that general
distinction.

No literature search proves novelty. All three original catalogue questions
retain their unresolved broader scope; none is marked fully solved by these
packages.

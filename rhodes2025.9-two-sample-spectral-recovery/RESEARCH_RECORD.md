# Research and novelty record

## Candidate result

For two samples from one taxon, the exact coalescence-time law identifies
every ancestral population edge, its endpoints and its constant rate, when
the rates and internal ages are separated. It also identifies the local
inheritance probability and the correlation of the two inheritance choices.
The graph may contain an arbitrary finite number of reticulations and blobs
of arbitrary level.

The proposed contribution is the **uniform edge-lifetime and incidence
reconstruction theorem** and its composition with literal two-lineage
transitions. Exponential-mixture uniqueness, Prony reconstruction and the
benefit of repeated sampling are not claimed as new.

## Primary work checked

| Primary source | Relevance and consequence for the claim |
|---|---|
| [Rhodes, Baños, Xu and Ané (2025), DOI 10.1016/j.aam.2024.102804](https://doi.org/10.1016/j.aam.2024.102804) | Section 7.3 supplies the single-sample-indistinguishable funnel examples and asks what additional samples identify. Its NMSC description permits edge-specific constant population sizes. The present result identifies the ancestral population DAG under explicit rate and age separation. |
| [Yu, Degnan and Nakhleh (2012), DOI 10.1371/journal.pgen.1002660](https://doi.org/10.1371/journal.pgen.1002660) | Coalescent-time mixtures already distinguish particular network models. Those examples and the mixture technique are credited. |
| [Pardi and Scornavacca (2015), DOI 10.1371/journal.pcbi.1004135](https://doi.org/10.1371/journal.pcbi.1004135) | Establishes important indistinguishability phenomena and reconstructible representations. It motivates caution about the observable and the comparison class; a displayed-tree statement is not substituted for the metric coalescent law. |
| [Zhu and Degnan (2017), DOI 10.1093/sysbio/syw097](https://doi.org/10.1093/sysbio/syw097) | Repeated sampling distinguishes particular networks that share displayed trees. The candidate does not repackage that example as its main theorem. |
| [Yang and Flouri (2022), DOI 10.1093/molbev/msac083](https://doi.org/10.1093/molbev/msac083) | Studies parameter identifiability and introgression recovery for specified models. The novelty claim is restricted to the uniform arbitrary-finite ancestral reconstruction argument. |
| [Fogg, Allman and Ané (2023), DOI 10.1093/sysbio/syad030](https://doi.org/10.1093/sysbio/syad030) | Supplies the correlated-inheritance model. Its two-copy diagonal probabilities are the literal factors used here; the local inverse recovers the pair-correlation parameter jointly with the inheritance probability. |
| [Mazet et al. (2016), DOI 10.1038/hdy.2015.104](https://doi.org/10.1038/hdy.2015.104) and [Rodríguez et al. (2018), DOI 10.1038/s41437-018-0148-0](https://doi.org/10.1038/s41437-018-0148-0) | IICR equivalence allows time-varying panmictic demography to mimic a structured two-copy law. Therefore identification is expressly within the finite, edgewise-constant, separated-rate class. |
| [Potts and Tasche (2013), DOI 10.1016/j.laa.2012.10.036](https://doi.org/10.1016/j.laa.2012.10.036) | Classical exact recovery of finite exponential sums from equally spaced samples. The decoder uses this standard Hankel/annihilating-polynomial/Vandermonde stage. |

Primary papers and publisher records were searched for coalescence-time
mixtures, multiple samples, arbitrary-network parameter identifiability,
correlated inheritance, and structured-coalescent/IICR equivalence. No same
arbitrary-finite edge-spectrum and incidence theorem was located in this
review. This is a provisional novelty assessment, not proof that no such
theorem exists.

## Mathematical review and strengthening

The first viable observation was that diagonal mass on an untouched active
edge evolves as a single exponential. A literal event argument then supplied
the missing ingredients: all active diagonals remain positive; fresh hybrid
parents receive only the child's diagonal mass times their pair-choice
probability; and every edge retains a constant absolute spectral amplitude
through unrelated events.

The spectral proof was strengthened to compare **unknown and different finite
edge sets**, using the union of their rates. It does not assume the rates,
topology or number of edges are supplied. Positive single-interval components
then recover their complete lifetimes, including the root stem.

Further consequences included joint recovery of independent/common/correlated
inheritance, preservation of incidence, full-network assembly from labelled
within-leaf pair laws, and detection of each binary event using at most the
second one-sided derivative of the density. The assembly discards amplitudes
when matching edges across leaves, since those amplitudes depend on the
sampled taxon.

The coordinating agent independently reviewed the mathematical chain and the
spectral/interval proof modules. The question owner independently reviewed
those modules and wrote the literal transition, history and inverse modules.
All reviews are source-level; no executable Lean validation is implied.

## What remains open

Equal rates may merge spectral labels; simultaneous events may merge vertex
labels. Unknown mutation-rate mixtures may hide the coalescence clock. Tiny
amplitudes and close rates can make exact identifiability statistically weak.
The present argument provides no stable estimator or uniform finite-sample
bound in these regimes. Boundary taxon labels outside a single taxon's
ancestral subgraph also require additional observations.

## Sequence-data continuation

**Catalogue status: Partial. Scoped-result status: Claimed.** The first draft
used metric genealogy laws. The continuation addresses the original
sequence-data observable directly under a linked JC model: common clock,
conditional site independence and one genealogy per block.

The centered match-product identity supplies the kth Laplace sample from k
linked sites. The new finite-complexity argument compares two actual edge
families of size at most B. It counts all M≤2B edges with multiplicity, clears
one positive linear denominator per edge, and obtains 2M endpoint terms of
degree M−1. Their literal forward filters give order at most 2M²≤8B². Hence a
single block law of length 8B²−1 determines all moments and, by classical
Hausdorff uniqueness, the coalescence-time law. The existing spectral theorem
then gives the network. The root stem is included in B.

This establishes a fixed finite block length for population-law
identifiability. It does not give a finite-locus topology accuracy guarantee
or an efficient numerical inversion algorithm. A common unknown global
mutation rate is absorbed into the time unit; topology and inheritance remain
identified and only the common absolute scale is lost.

Additional primary sources checked:

- [Lohse, Harrison and Barton (2011), DOI 10.1534/genetics.111.129569](https://doi.org/10.1534/genetics.111.129569): established coalescent generating-function/Laplace likelihood methods for linked sequence blocks. The observation transform is credited.
- [Bhaskar and Song (2014), DOI 10.1214/14-AOS1264](https://doi.org/10.1214/14-AOS1264): finite-complexity demographic identifiability from finitely many Laplace samples. Finite-sample transform identifiability as a strategy is credited; the present argument uses actual network endpoint terms.
- [Hausdorff (1921), DOI 10.1007/BF01378337](https://doi.org/10.1007/BF01378337): compact-interval moment uniqueness, used as standard background.
- [Hoeffding (1963), DOI 10.1080/01621459.1963.10500830](https://doi.org/10.1080/01621459.1963.10500830): standard bounded-prefix-score concentration and the stated union bound.

No same arbitrary-DAG, fixed linked-block bound was found in this bounded
review. Novelty remains provisional. The coordinating agent independently
wrote the forward-filter module; the owner reviewed it and wrote the literal
JC and actual-edge clearing modules. Two peer agents reviewed the mathematical
sequence implication, and the coordinator and one peer independently checked
all three source modules. No Lean compilation is implied.

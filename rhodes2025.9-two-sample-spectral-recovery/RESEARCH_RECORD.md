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

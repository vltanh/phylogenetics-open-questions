# Establish a fixed-temperature barrier for the common-topology mixture

`stefankovic2007-pitfalls.6` · Section '5-Taxon Mixtures and Slow Mixing of MCMC Methods', p. 119. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-statistics/stefankovic2007-pitfalls/paper.pdf#page=7) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-statistics/stefankovic2007-pitfalls/questions.toml#L57)

Analyse the convergence rate of Metropolis-coupled MCMC (MC3), as used in MrBayes, on such mixtures; the paper's results say nothing about it and the authors hope their tools will serve future theoretical work on MrBayes's convergence.

A draft on GitHub proves exponential worst-initialization mixing time for the cold coordinate on the source’s same-topology Jukes–Cantor mixture, using a fixed finite ladder of positive inverse temperatures, local NNI moves and swaps. Ladders with inverse temperatures approaching zero, other topology proposals and typical starting states remain unclassified.

## Results and evidence

- **An exponential fixed-ladder barrier for a common-topology JC mixture** (partial answer). Directly applies to the source’s common-topology mixture under the stated fixed-ladder and proposal conditions. Other ladders, moves and starting distributions remain unclassified. [Answer](../../../answers/answer--stefankovic2007-pitfalls.6-tempering.json) · [Scope record](../../../relationships/stefankovic2007-pitfalls.6--answer--stefankovic2007-pitfalls.6-tempering.json)

Proofs and source comparisons are in [stefankovic2007-pitfalls.6-tempering/README.md](../../../answers/packages/stefankovic2007-pitfalls.6-tempering/README.md).

Source-page evidence for this comparison: normalized full quotation found. Physical PDF page(s): 7.

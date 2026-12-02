# Specify when fixed-temperature coupling retains an exponential barrier

`mossel2006.4` · Section 3 (Future directions), p. 2233. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-gene-tree/mossel2006/paper.pdf#page=19) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-gene-tree/mossel2006/questions.toml#L35)

Analyse Metropolis-coupled MCMC (MC3), as used in MrBayes, on such mixtures; it is unclear whether the paper's techniques extend that far.

A draft on GitHub gives an exponential worst-initialization bound for the cold coordinate on the original different-topology mixture. It assumes a finite ladder of fixed positive inverse temperatures, single-replica updates moving at most one NNI and swaps that preserve the product target. Vanishing inverse temperatures and typical initializations remain open.

## Results and evidence

- **Fixed heating leaves an exponential barrier in phylogenetic MC3** (partial answer). The draft answers/packages/mossel2005.1-tempering-barriers, Theorems 2.4 and 3.3, uses the different-topology mixture from the 2006 paper and its exponential NNI barrier. The result concerns fixed finite positive inverse-temperature ladders, single-replica local moves, swaps, and worst-case initializations. See answers/packages/stefankovic2007-pitfalls.6-tempering/README.md. [Answer](../../../answers/answer--mossel2005.1-tempering-barriers.json) · [Scope record](../../../relationships/mossel2006.4--answer--mossel2005.1-tempering-barriers.json)

Proofs and source comparisons are in [mossel2005.1-tempering-barriers/README.md](../../../answers/packages/mossel2005.1-tempering-barriers/README.md), [stefankovic2007-pitfalls.6-tempering/README.md](../../../answers/packages/stefankovic2007-pitfalls.6-tempering/README.md).

Source-page evidence for this comparison: normalized full quotation found. Physical PDF page(s): 19.

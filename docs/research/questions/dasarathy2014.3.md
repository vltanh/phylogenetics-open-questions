# Determine which rate models preserve METAL guarantees

`dasarathy2014.3` · Section II (Main results), after Theorem 4, p. 2040. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-statistics/dasarathy2014/paper.pdf#page=4) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-statistics/dasarathy2014/questions.toml#L54)

Generalize the data-requirement analysis of METAL to the case where the mutation rate of each population is allowed to vary across gene trees.

Allman, Long and Rhodes give a four-taxon example in which a locus-wide rate multiplier defeats an unrestricted nonclock guarantee. A draft on GitHub gives a finite-sample upper bound under bounded population-specific rates drawn independently across populations and loci. General dependence among population rates within a locus remains open.

## Results and evidence

- **Independent population-rate mixtures preserve the METAL tree metric** (partial answer). The draft answers/packages/metal.1-random-rates supplies a finite-sample upper bound for finite population-specific rate laws sampled independently across populations and loci, with bounded rate envelopes for JC. Dependence within a locus across population rates remains outside this claim. See answers/packages/dasarathy2014.3-metal-source-scope/README.md. [Answer](../../../answers/answer--metal.1-random-rates.json) · [Scope record](../../../relationships/dasarathy2014.3--answer--metal.1-random-rates.json)
- **Literature evidence for metal.1** (partial answer). Journal Example 3 of Allman, Long and Rhodes gives a four-taxon JC locus-wide rate multiplier for which no unrestricted nonclock METAL guarantee is possible. Their ultrametric result supplies a different sufficient model. See answers/packages/dasarathy2014.3-metal-source-scope/README.md. [Answer](../../../answers/literature--metal.1.json) · [Scope record](../../../relationships/dasarathy2014.3--literature--metal.1.json)

Proofs and source comparisons are in [dasarathy2014.3-metal-source-scope/README.md](../../../answers/packages/dasarathy2014.3-metal-source-scope/README.md), [metal.1-random-rates/README.md](../../../answers/packages/metal.1-random-rates/README.md).

Source-page evidence for this comparison: approximate character match 98.37%; page needs confirmation. Physical PDF page(s): 4.

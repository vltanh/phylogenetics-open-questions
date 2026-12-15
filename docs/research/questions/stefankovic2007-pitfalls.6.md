# How hot must a replica be to cross a phylogenetic likelihood barrier?

[The source question](../../../questions/stefankovic2007-pitfalls.6.json) concerns Metropolis coupling in the common-topology Jukes–Cantor mixture in [Figure 6, p. 119](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-statistics/stefankovic2007-pitfalls/paper.pdf#page=7). The same topology generates both components. The [detailed paper](https://www.cs.rochester.edu/~stefanko/Publications-new/J12.pdf) proves the NNI comparisons in Section 9. The [constrained likelihood calculation](../../../answers/packages/stefankovic2007-pitfalls.5-jc-spr-tbr/docs/paper.pdf) covers the remaining competing topologies.

## Partial answer

For fixed positive inverse temperatures the [draft](../../../answers/packages/stefankovic2007-pitfalls.6-tempering/docs/paper.pdf) proves an exponential worst-start lower bound on cold topology mixing. It allows a TBR, SPR or NNI at one replica or a permutation, with the stated stationary product law and priors. For changing ladders, if the replica count and prior ratios are polynomially bounded, polynomial mixing requires $bN=O(\log N)$ for minimum inverse temperature $b$ and site count $N$.

The draft proves sufficiency for a specified random-scan sampler with a uniform prior on topologies and edge probabilities, independent branch redraws, local NNI proposals, direct hot swaps and inverse-polynomial attempt probabilities. The rate for the full MrBayes transition scheme and behavior from typical starts remain open.

[Answer](../../../answers/answer--stefankovic2007-pitfalls.6-tempering.json) · [Scope](../../../relationships/stefankovic2007-pitfalls.6--answer--stefankovic2007-pitfalls.6-tempering.json) · [Proof map and tests](../../../answers/packages/stefankovic2007-pitfalls.6-tempering/README.md)

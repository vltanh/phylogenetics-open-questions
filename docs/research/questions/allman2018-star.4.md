# Identifying the root from gene-tree splits

Split probabilities under the multispecies coalescent identify a generic rooted binary species tree on at least five taxa. In the six-taxon three-cherry case, linear scores distinguish the root placements for every positive finite resolving length. On four taxa, distinct rootings can give identical probabilities for every split. Smaller unrooted trees have no informative splits.

The result uses one gene lineage per taxon and exact population split probabilities. The general assertion is generic. The proof uses the published topology reduction and the explicit linear scores in the six-taxon exceptional case. The Lean declarations cover that case and the quartet obstruction.

[Paper](../../../answers/packages/allman2018-splits.3-six-taxon-root/docs/paper.pdf) · [Proof map](../../../answers/packages/allman2018-splits.3-six-taxon-root/docs/FORMALIZATION.md)

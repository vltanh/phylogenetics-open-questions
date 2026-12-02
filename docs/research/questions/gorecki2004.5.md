# Optimize DLT over binary refinements of soft polytomies

`gorecki2004.5` · Section 6 (Future work), p. 324. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-species-tree/gorecki2004/paper.pdf#page=9) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-species-tree/gorecki2004/questions.toml#L68)

Extend DLT reconciliation to a gene tree and a species graph based on non-binary trees, so that non-binary taxonomies (e.g. bacterial) can be analysed.

A draft on GitHub extends the original transfer model to soft polytomies by optimizing over their binary refinements. The treatment covers multifurcations interpreted as unresolved binary events. Simultaneous hard multifurcations still require a definition of event costs.

## Results and evidence

- **Minimum DLT score over soft resolutions of both gene and species branchings** (partial answer). Complete for soft polytomies resolved into binary events with the original transfer hypotheses retained. Hard simultaneous multifurcations and their event costs are outside this result. [Answer](../../../answers/answer--gorecki2004.5-soft-refinements.json) · [Scope record](../../../relationships/gorecki2004.5--answer--gorecki2004.5-soft-refinements.json)

Proofs and source comparisons are in [gorecki2004.5-soft-refinements/README.md](../../../answers/packages/gorecki2004.5-soft-refinements/README.md).

## Executable checks

- [answers/packages/gorecki2004.5-soft-refinements/verify.py](../../../answers/packages/gorecki2004.5-soft-refinements/verify.py) returned success. 36 soft scores agree with exhaustive pairs of binary refinements

Source-page evidence for this comparison: normalized full quotation found. Physical PDF page(s): 9.

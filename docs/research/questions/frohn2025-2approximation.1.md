# Bound parsimony approximability beyond tree-child networks

`frohn2025-2approximation.1` · Section 5 (Concluding remarks), first explicit question, p. 144. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-network/frohn2025-2approximation/paper.pdf#page=20) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-network/frohn2025-2approximation/questions.toml#L4)

To what extent can the 2-approximation for softwired parsimony be generalized beyond rooted binary tree-child networks, for instance to subclasses of tree-based networks such as orchard networks?

A draft on GitHub rules out a constant approximation on all binary orchard networks unless $\mathrm P=\mathrm{NP}$, even with two states and simultaneous temporal, stack-free and tree-sibling restrictions. With $p$ states and $b$ internal vertices lacking a tree child, it gives a factor-two algorithm in $p^b$ times polynomial time. Further superclasses remain to be classified.

## Results and evidence

- **A factor-two approximation beyond tree-child networks with boundedly many omnians** (partial answer). If b nonleaf vertices have only reticulation children and p states occur, single-character softwired parsimony on a rooted binary network admits a factor-two approximation in pᵇ times polynomial time. A single polynomial run gives score at most 2 OPT + b(p−1). The classification of further superclasses remains open. [Answer](../../../answers/answer--frohn2025-2approximation.1-bounded-omnians.json) · [Scope record](../../../relationships/frohn2025-2approximation.1--answer--frohn2025-2approximation.1-bounded-omnians.json)
- **Inapproximability of softwired parsimony on temporal stack-free orchard networks** (partial answer). There is no polynomial constant-factor approximation for single-character softwired parsimony on all binary orchard networks unless $\mathrm{P} = \mathrm{NP}$, even with simultaneous temporality, stack-freeness, the tree-sibling property and two states. The reduction is from unweighted fixed-rank uniform hypergraph vertex cover. [Answer](../../../answers/answer--frohn2025-2approximation.1-orchard-cover-hardness.json) · [Scope record](../../../relationships/frohn2025-2approximation.1--answer--frohn2025-2approximation.1-orchard-cover-hardness.json)

Proofs and source comparisons are in [frohn2025-2approximation.4-cover-reduction/README.md](../../../answers/packages/frohn2025-2approximation.4-cover-reduction/README.md).

## Executable checks

- [answers/packages/frohn2025-2approximation.4-cover-reduction/verify.py](../../../answers/packages/frohn2025-2approximation.4-cover-reduction/verify.py) returned success. rank 2, vertices 2, auxiliary False: 2 instances, 5 switchings rank 2, vertices 3, auxiliary False: 8 instances, 125 switchings rank 2, vertices 4, auxiliary False: 64 instances, 15625 switchings rank 3, vertices 3, auxiliary False: 2 instances, 17 switchings rank 3, vertices 4, auxiliary False: 16 instances, 83521 switchings rank 4, vertices 5, auxiliary False: 16 instances, 41281 switchings rank 3, vertices 4, auxiliary True: 11 instances, 24833 switchings rank 4, vertices 5, auxiliary True: 6 instances, 5121 switchings
- [answers/packages/frohn2025-2approximation.4-cover-reduction/verify_repair.py](../../../answers/packages/frohn2025-2approximation.4-cover-reduction/verify_repair.py) returned success. 256 characters on 2 states, 2 repaired vertices 27 characters on 3 states, 2 repaired vertices

Source-page evidence for this comparison: normalized full quotation found. Physical PDF page(s): 20.

# Determine the approximation complexity of tree-child parsimony

`frohn2025-2approximation.4` · Section 5 (Concluding remarks), p. 144. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-network/frohn2025-2approximation/paper.pdf#page=20) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-network/frohn2025-2approximation/questions.toml#L35)

Is softwired parsimony on rooted binary tree-child networks APX-hard, or does it admit a polynomial-time approximation scheme (PTAS)?

A draft on GitHub proves APX-completeness for single-character softwired parsimony on rooted binary tree-child networks. A reduction from bounded-degree vertex cover gives hardness already for a two-state character on temporal normal networks. Membership in APX uses Frohn and Kelk’s published factor-two algorithm.

## Results and evidence

- **APX-completeness of binary tree-child softwired parsimony** (resolution). Single-character softwired parsimony is APX-complete on rooted binary tree-child networks, already APX-hard with a two-state character on temporal normal networks where each reticulation is the parent of a leaf. A doubled-edge L-reduction from vertex cover has constants 2 and 1/2. [Answer](../../../answers/answer--frohn2025-2approximation.4-cover-hardness.json) · [Scope record](../../../relationships/frohn2025-2approximation.4--answer--frohn2025-2approximation.4-cover-hardness.json)

Proofs and source comparisons are in [frohn2025-2approximation.4-cover-reduction/README.md](../../../answers/packages/frohn2025-2approximation.4-cover-reduction/README.md).

## Executable checks

- [answers/packages/frohn2025-2approximation.4-cover-reduction/verify.py](../../../answers/packages/frohn2025-2approximation.4-cover-reduction/verify.py) returned success. rank 2, vertices 2, auxiliary False: 2 instances, 5 switchings rank 2, vertices 3, auxiliary False: 8 instances, 125 switchings rank 2, vertices 4, auxiliary False: 64 instances, 15625 switchings rank 3, vertices 3, auxiliary False: 2 instances, 17 switchings rank 3, vertices 4, auxiliary False: 16 instances, 83521 switchings rank 4, vertices 5, auxiliary False: 16 instances, 41281 switchings rank 3, vertices 4, auxiliary True: 11 instances, 24833 switchings rank 4, vertices 5, auxiliary True: 6 instances, 5121 switchings
- [answers/packages/frohn2025-2approximation.4-cover-reduction/verify_repair.py](../../../answers/packages/frohn2025-2approximation.4-cover-reduction/verify_repair.py) returned success. 256 characters on 2 states, 2 repaired vertices 27 characters on 3 states, 2 repaired vertices

Source-page evidence for this comparison: normalized full quotation found. Physical PDF page(s): 20.

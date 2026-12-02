# Transfer fixed approximation factors below two to vertex cover

`frohn2025-2approximation.3` · Section 5 (Concluding remarks), third explicit question, p. 144. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-network/frohn2025-2approximation/paper.pdf#page=20) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-network/frohn2025-2approximation/questions.toml#L28)

Is there a polynomial-time approximation algorithm for softwired parsimony on rooted binary tree-child networks with approximation factor better than 2?

A draft on GitHub transfers any fixed approximation factor below two on binary tree-child networks to simple unweighted vertex cover. Khot and Regev’s theorem gives an obstruction under the Unique Games Conjecture. The stronger NP-hardness conclusion relies on Corollary 1.2 of a September 2026 preprint whose proof has not been independently checked here. A factor approaching two with the input size remains outside the reduction’s fixed-factor conclusion.

## Results and evidence

- **The fixed factor-two threshold for binary tree-child softwired parsimony** (resolution). Every fixed factor $\alpha < 2$ for binary tree-child softwired parsimony transfers to simple unweighted vertex cover. The 2026 vertex-cover preprint, Corollary 1.2, implies NP-hardness for each fixed $1 \le \alpha < 2$. Khot–Regev gives the earlier independent Unique Games conditional conclusion. Savings approaching zero with input size remain outside both arguments. [Answer](../../../answers/answer--frohn2025-2approximation.3-fixed-factor-threshold.json) · [Scope record](../../../relationships/frohn2025-2approximation.3--answer--frohn2025-2approximation.3-fixed-factor-threshold.json)

Proofs and source comparisons are in [frohn2025-2approximation.4-cover-reduction/README.md](../../../answers/packages/frohn2025-2approximation.4-cover-reduction/README.md).

## Executable checks

- [answers/packages/frohn2025-2approximation.4-cover-reduction/verify.py](../../../answers/packages/frohn2025-2approximation.4-cover-reduction/verify.py) returned success. rank 2, vertices 2, auxiliary False: 2 instances, 5 switchings rank 2, vertices 3, auxiliary False: 8 instances, 125 switchings rank 2, vertices 4, auxiliary False: 64 instances, 15625 switchings rank 3, vertices 3, auxiliary False: 2 instances, 17 switchings rank 3, vertices 4, auxiliary False: 16 instances, 83521 switchings rank 4, vertices 5, auxiliary False: 16 instances, 41281 switchings rank 3, vertices 4, auxiliary True: 11 instances, 24833 switchings rank 4, vertices 5, auxiliary True: 6 instances, 5121 switchings
- [answers/packages/frohn2025-2approximation.4-cover-reduction/verify_repair.py](../../../answers/packages/frohn2025-2approximation.4-cover-reduction/verify_repair.py) returned success. 256 characters on 2 states, 2 repaired vertices 27 characters on 3 states, 2 repaired vertices

Source-page evidence for this comparison: normalized full quotation found. Physical PDF page(s): 20.

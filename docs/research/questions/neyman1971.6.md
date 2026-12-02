# Allow asymmetric substitution destinations in Neyman’s triplet model

`neyman1971.6` · Section 4, Model 1, p. 16. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-gene-tree/neyman1971/paper.pdf#page=16) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-gene-tree/neyman1971/questions.toml#L85)

Generalize Model 1 so that the conditional substitution probabilities $r_{ij}$ depend on both the original and the new occupant instead of all equalling $1/(s-1)$.

Neyman’s constant-rate jump construction allows an arbitrary zero-diagonal row-stochastic destination matrix $R$. The transition law is $\exp(\lambda t(R-I))$. A draft on GitHub sums the labelled tree probabilities into Neyman’s five equality classes for any finite alphabet and any ancestral distribution.

## Results and evidence

- **Unequal substitution destinations at a common event rate** (resolution). Every finite zero-diagonal row-stochastic jump matrix $R$ and common event rate $\lambda$ give the transition matrix $\exp(\lambda t(R-I))$. Summing the tree likelihood over the states in each observed equality class gives Neyman’s five cell probabilities, for any ancestral distribution. [Answer](../../../answers/answer--neyman1971.6-directed-jump-matrix.json) · [Scope record](../../../relationships/neyman1971.6--answer--neyman1971.6-directed-jump-matrix.json)

Proofs and source comparisons are in [neyman1971-site-and-jump-models/README.md](../../../answers/packages/neyman1971-site-and-jump-models/README.md).

Source-page evidence for this comparison: approximate character match 98.37%; page needs confirmation. Physical PDF page(s): 16.

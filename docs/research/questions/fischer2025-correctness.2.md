# Determine the global parsimony cases covered by the first two exact layers

`fischer2025-correctness.2` · Section 4 (Discussion and Outlook), p. 632. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-gene-tree/fischer2025-correctness/paper.pdf#page=18) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-gene-tree/fischer2025-correctness/questions.toml#L11)

Whether, for k below the bound of Theorem 3, every binary phylogenetic tree T is the unique maximum parsimony tree for Ak(T) also outside its NNI neighborhood.

Fischer establishes global strict uniqueness for exact-layer binary characters at $k=1$, and at $k=2$ for $n\ge9$. These cases cover the corresponding layers in the range of Theorem 3. Comparing every distant tree at $k\ge3$ remains open.

## Results and evidence

- **Global exact-layer parsimony at scores one and two** (partial answer). Covers all distant competitors for $k=1$ or $k=2$ in Theorem 3’s range. The question remains open there for $k\ge 3$. [Answer](../../../answers/literature--fischer2025-correctness.3-small-layers.json) · [Scope record](../../../relationships/fischer2025-correctness.2--literature--fischer2025-correctness.3-small-layers.json)

Proofs and source comparisons are in [fischer2025-correctness.3-global-scope/README.md](../../../answers/packages/fischer2025-correctness.3-global-scope/README.md).

Source-page evidence for this comparison: normalized full quotation found. Physical PDF page(s): 18.

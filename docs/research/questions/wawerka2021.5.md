# Resolve duplication conflicts on tree-child networks

`wawerka2021.5` · Section 7 (Conclusions, Future Outlooks), p. 17:16. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-network/wawerka2021/paper.pdf#page=16) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-network/wawerka2021/questions.toml#L32)

Generalize the resolution of conflicts in the usage of reticulation edges to other cost functions, such as the gene duplication cost.

The journal algorithm computes an optimal relaxed duplication scenario on a rooted binary gene tree and tree-child network in $O(|G||N|)$ time. Branching on conflicting choices gives the exact optimum over displayed trees and may require exponentially many switchings. This handles the duplication-only objective named in the conference paper. Joint duplication–loss cost is a separate problem.

## Results and evidence

- **Literature evidence for wawerka2021.5** (resolution). The primary 2022 algorithm handles the exact duplication-only cost named in the WABI formulation under its tree-child restriction. The later combined duplication–loss question is distinct. See answers/packages/brejova2017.2-source-comparisons/README.md. [Answer](../../../answers/literature--wawerka2022.5.json) · [Scope record](../../../relationships/wawerka2021.5--literature--wawerka2022.5.json)

Proofs and source comparisons are in [brejova2017.2-source-comparisons/README.md](../../../answers/packages/brejova2017.2-source-comparisons/README.md).

Source-page evidence for this comparison: normalized full quotation found. Physical PDF page(s): 16.

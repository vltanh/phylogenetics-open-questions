# Construct a linear-excess phylogeny on radius-two data

`awasthi2012.1` · Section 1 (Introduction), pp. 26–27; Section 5 (Discussion and Open Problems), p. 35. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-combinatorics/awasthi2012/paper.pdf#page=11) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-combinatorics/awasthi2012/questions.toml#L4)

For binary near-perfect phylogeny with optimal cost $d + q$, can the additive guarantee $d + O(q^2)$ be improved to $d + o(q^2)$, or even to a polynomial-time algorithm outputting a phylogenetic tree of cost $d + O(q)$?

A draft on GitHub gives a deterministic polynomial-time algorithm of length at most $d+2q$ when an observed taxon lies within Hamming distance two of every taxon. Here $d$ counts varying binary coordinates and $d+q$ is the optimum length. The algorithm does not require $q$. A subquadratic excess guarantee for arbitrary binary inputs remains open.

## Results and evidence

- **Linear excess for binary phylogenies within observed Hamming radius two** (partial answer). Answers the linear-excess target throughout the observed radius-two class. A subquadratic-excess guarantee for unrestricted binary data remains open. [Answer](../../../answers/answer--awasthi2012.1-radius-two.json) · [Scope record](../../../relationships/awasthi2012.1--answer--awasthi2012.1-radius-two.json)

Proofs and source comparisons are in [awasthi2012.1-radius-two/README.md](../../../answers/packages/awasthi2012.1-radius-two/README.md).

## Executable checks

- [answers/packages/awasthi2012.1-radius-two/check.py](../../../answers/packages/awasthi2012.1-radius-two/check.py) returned success. 75 graph reductions and 11 active-coordinate padding identities passed. 1098 terminal sets passed, including every centred instance in four dimensions.

Source-page evidence for this comparison: normalized full quotation found. Physical PDF page(s): 11.

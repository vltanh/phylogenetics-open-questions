# Maximum quartet consistency beyond the source benchmark sizes

`morgado2010.1` · Section 7, p. 385 · [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-combinatorics/morgado2010/paper.pdf#page=23) · [Archived formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-combinatorics/morgado2010/questions.toml#L4)

The source optimizes complete tables on subsets of size 10 or 15. A draft solves generated tables on 20, 24 and 28 taxa at 1, 5 and 10 percent perturbation. For each input the stored tree attains a lower bound from disjoint conflicts. The checker verifies the tree and excludes each block on its own five labels. The results concern the seeded synthetic inputs.

[Draft and checks](../../../answers/packages/morgado2010.2-quartet-packing/README.md) · [Answer](../../../answers/answer--morgado2010.2-quartet-packing.json) · [Scope](../../../relationships/morgado2010.1--answer--morgado2010.2-quartet-packing.json)

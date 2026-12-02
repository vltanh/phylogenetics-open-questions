# Identify network classes determined by their cluster multiset

`asano2012.5` · Section 7 (Final remarks), fifth open problem, p. 89. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-geometry/asano2012/paper.pdf#page=13) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-geometry/asano2012/questions.toml#L32)

Which structural restrictions on phylogenetic networks make the Robinson–Foulds distance a metric (it is one on tree-child time-consistent networks), and do such restrictions coincide with biologically meaningful classes of networks?

Hellmuth and coauthors show that the cluster multiset determines a semi-regular network within that class, and a phylogenetic quasi-binary level-one network within its class. Their binary level-two tree-child counterexamples show where this distinction fails. The broader request for biologically meaningful restrictions remains open.

## Results and evidence

- **Hardwired multiset RF separates semi-regular and quasi-binary level-one classes** (partial answer). Theorems 5 and 15 and Figure 17 give exact sufficient restrictions and counterexamples. The original also asks about biologically meaningful restrictions in a broader sense. [Answer](../../../answers/answer--asano2012.5-cluster-identification.json) · [Scope record](../../../relationships/asano2012.5--answer--asano2012.5-cluster-identification.json)

Proofs and source comparisons are in [asano2012.5-cluster-identification/README.md](../../../answers/packages/asano2012.5-cluster-identification/README.md).

Source-page evidence for this comparison: normalized full quotation found. Physical PDF page(s): 13.

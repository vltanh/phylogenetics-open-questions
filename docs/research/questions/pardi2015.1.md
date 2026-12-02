# Identify an obstruction to equivalent networks with distinct path lengths

`pardi2015.1` · Methods, Uniqueness of the Canonical Form for Networks Satisfying the NELP Property, p. 20. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-network/pardi2015/paper.pdf#page=20) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-network/pardi2015/questions.toml#L4)

Conjecture: a funnel-free network satisfying the NELP property cannot be indistinguishable from a funnel-free network violating the NELP property, so that networks with the NELP property have a unique canonical form among all networks.

A draft on GitHub proves the conjecture when equal-length root-to-leaf paths to a common taxon separate openly. This covers every single-length-per-edge competitor. In the general finite multivalued model two paths can first differ in their length on the same edge, and that case remains open.

## Results and evidence

- **An open-separation consequence of NELP uniqueness** (partial answer). The proof covers every openly separating collision. Collisions that first differ only in their length on the same edge remain possible in the general finite multivalued model. [Answer](../../../answers/answer--pardi2015.1-open-separation.json) · [Scope record](../../../relationships/pardi2015.1--answer--pardi2015.1-open-separation.json)

Proofs and source comparisons are in [pardi2015.1-open-separation/README.md](../../../answers/packages/pardi2015.1-open-separation/README.md).

Source-page evidence for this comparison: normalized full quotation found. Physical PDF page(s): 20.

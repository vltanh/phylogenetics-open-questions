# Identify an obstruction to equivalent networks with distinct path lengths

`pardi2015.1` · Methods, Uniqueness of the Canonical Form for Networks Satisfying the NELP Property, p. 20. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-network/pardi2015/paper.pdf#page=20) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-network/pardi2015/questions.toml#L4)

Conjecture: a funnel-free network satisfying the NELP property cannot be indistinguishable from a funnel-free network violating the NELP property, so that networks with the NELP property have a unique canonical form among all networks.

## Open separation and multiple lengths

By Lemma 14(ii) of the [supplement](https://doi.org/10.1371/journal.pcbi.1004135.s001), paths that first take different outgoing edges must also separate openly in an indistinguishable NELP network. This excludes every potential violator with a single length per edge.

The [stem shift draft](../../../answers/packages/pardi2015.1-open-separation/docs/paper.pdf) treats the possibility of choosing different lengths on one edge. A mixed pair exists exactly when a branching NELP network has the realizable common factor of Theorem 2. At some nonroot branching vertex of the original NELP network every outgoing length would be a signed sum of lengths below that vertex. Theorem 4 bounds the size and lengths of all competitors for a prescribed NELP network.

[Scope](../../../relationships/pardi2015.1--answer--pardi2015.1-open-separation.json) · [Lean proof map and search](../../../answers/packages/pardi2015.1-open-separation/README.md)

## Pair restrictions

A [separate draft](../../../answers/packages/pardi2015.1-two-taxon-reduction/README.md) reduces the problem to two taxa with positive integer lengths and proves the case of tree topology on either side. Joint realizability in the general stem factorization remains open.

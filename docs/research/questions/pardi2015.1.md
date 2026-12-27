# Indistinguishable weighted networks with different NELP status

The NELP conjecture of Pardi and Scornavacca is false. A funnel-free network with unique weighted path lengths for each pair of endpoints and a funnel-free network with a collision display exactly the same rooted weighted trees. The counterexample uses two taxa, edge values in {1, 2} and just one multivalued edge. The general family permits arbitrary positive stem, increment, branch and terminal lengths.

The shared tree set records the root and every branch length, with no multiplicities. The example disproves uniqueness among all canonical forms. The published uniqueness theorem within the NELP class still applies. NELP status is invariant when either network has tree topology.

[Paper](../../../answers/packages/pardi2015.1-two-taxon-reduction/docs/paper.pdf) · [Proof map](../../../answers/packages/pardi2015.1-two-taxon-reduction/docs/FORMAL_SCOPE.md) · [Exact example](../../../answers/packages/pardi2015.1-two-taxon-reduction/checks/counterexample.py)

## Path separation

The [stem shift paper](../../../answers/packages/pardi2015.1-open-separation/docs/paper.pdf) characterizes the common shift needed for a mixed pair. The construction uses offsets zero and d. The potential violator needs an edge with more than one allowed length, by the open separation property in [Lemma 14 of the supplement](https://doi.org/10.1371/journal.pcbi.1004135.s001).

[Conjecture and source](../../../questions/pardi2015.1.json) · [Companion proof map](../../../answers/packages/pardi2015.1-open-separation/README.md)

## Sharp size bound

Among indistinguishable funnel-free networks with different NELP status on n ≥ 2 taxa, the least possible number of vertices on the NELP side is n + 5. The bound is attained with edge values in {1, 2}. An exact characterization of the edge lengths on the attaining topology gives a realizable common factor of the stem rows.

The example and the size bound concern complete rooted weighted display sets. The common shift obstruction excludes generic assignments and single-valued violators. The finite search decides whether a fixed rational NELP network has any funnel-free competitor violating NELP.

[Paper](../../../answers/packages/pardi2015.1-open-separation/docs/paper.pdf) · [Proof map](../../../answers/packages/pardi2015.1-open-separation/docs/FORMALIZATION.md) · [Exact search](../../../answers/packages/pardi2015.1-open-separation/decide.py)

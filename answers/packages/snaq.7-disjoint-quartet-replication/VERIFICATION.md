# Verification

## Mathematics

The published SNaQ discussion requires both a taxon-overlap bound and no
shared internal edges. The construction shares internal edges. With the
same strictly positive quartet marginal on every quartet, weighted
Cauchy–Schwarz gives the upper envelope. Full gene-tree support gives strict
inequality for finite trees. The holding-time product and four independent
stems yield the uniform lower bound. The exact finite tests calculate the
eight-taxon joint law from labeled lineage partitions and check the common
marginals and weighted bounds.

[Solís-Lemus and Ané, Discussion, p. 18](https://doi.org/10.1371/journal.pgen.1005896)

## Lean

The pinned library and Solution build. Comparator matches the Challenge
and replays the Solution with Lean, NanoDa and verified Con-Ron. The project
axiom audit permits `propext`, `Classical.choice` and `Quot.sound`.

Lean verifies finite energy and mixture bounds, the holding-time product,
the conditional tail arithmetic, stem reduction, quartet disjointness,
graft pruning and score identities. The manuscript constructs the
continuous-time MSC tree experiment, identifies the stem probabilities,
and proves the sharp supremum and non-attainment for actual trees.

# Proof map

The [theorem map](theorem-map.tsv) identifies the paper statements, proof declarations and exported targets. The [reference table](paper_routes.tsv) records references in each numbered proof. The [audit](../lean/scripts/Audit.lean) follows declaration dependencies to the other mapped results. The [route checker](../checks/check_routes.py) groups these by label and compares the groups with the manuscript.

## Counterexamples with prescribed indegrees

[ParityDefs](../lean/RawDeck/ParityDefs.lean) uses `Fin n` for taxon labels and `Site d` for internal vertex codes. Active codes and the edge and taxon relations specify a simple graph. The graph has no arcs out of a taxon. `Admissible` encodes the finite support, topological ordering, unique branching root, incident arcs and exclusion of internal sinks and unary vertices. `Profile` enumerates the parents of each taxon by a distinguished vertex and an injective family indexed by `Fin (d i)` disjoint from it.

[Parity](../lean/RawDeck/Parity.lean) proves the coordinate flip and construction. `layered_reduced` excludes suppression for every replacement of the taxon arcs. Consequently `restrictTaxa` can retain the active internal vertices and all their arcs. Taxa outside the named subset are absent. `SameRestrictions` includes this reducedness check and an isomorphism for every proper subset. `no_forward` rules out even a root-fixing arc-preserving map on the full graph. `prescribed_failure` combines those results with the indegree, disjoint path and shortcut properties.

## Reconstruction

[Defs](../lean/RawDeck/Defs.lean) uses separate finite sets of natural numbers for internal vertices and taxon labels. Parent multisets retain internal multiplicities. A function gives the unique parent of each label. `Valid` permits several sources. `Rooted` selects the unique-source case. A permutation of internal names preserves the actual parent multisets and taxon attachments.

[Counts](../lean/RawDeck/Counts.lean) justifies the local suppression in `card`. [Witness](../lean/RawDeck/Witness.lean) proves the terminal alternative, sibling recognition and degree test. [Isomorphism](../lean/RawDeck/Isomorphism.lean) and [Inverse](../lean/RawDeck/Inverse.lean) transport degrees and lift the card isomorphisms. [Main](../lean/RawDeck/Main.lean) proves the determining set and full deck results. [Sample](../lean/RawDeck/Sample.lean) supplies the fixed sample guarantee for finding sibling witnesses after the sink scan.

The [executable checks](../checks/verify.py), complexity bounds and cited theorems on pruned subnets lie outside the Lean statements.

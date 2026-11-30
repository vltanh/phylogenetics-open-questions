# Research record

## Question and selection

`tinnik.3`, from the conclusions of Allman, Baños, Mitchell and Rhodes (2024),
asks about theoretical limits and practical identifiability of internal blob
structure under noise. It was selected after excluding prior project work on
B-quartet closure, adaptive reconstruction, dependent-quartet e-values,
correlated inheritance, dense quarnet recognition and distance collisions.
The new package concerns finite sampling of a hidden internal attachment.

## Established

1. An explicit rooted binary level-`r` family with `r+3` taxa and a single blob.
   Every local inheritance probability equals one half. Every coalescent arc
   length is `tau` or `2 tau`; a chronological realization uses only polynomial
   height and population-size ratios.
2. A rare-source experiment with mass `2^-r`. Common selected species trees
   agree, including their coalescent lengths. The conditional NMSC genealogy
   laws agree by the one-lineage argument, including calendar-time metrics.
3. The exact optimal error `(1-2^-r)^M/2` for direct displayed-tree observations,
   and the same expression as a lower bound for any common downstream channel.
4. Explicit nonzero quartet separation at fixed `tau=log(2)`, an optimal
   count-contrast test for the promised pair, and matching order `4^r` sample
   dependence at average testing error one eighth for this fixed quartet.

## Prior art checked

- Allman et al., *TINNiK* (2024),
  <https://doi.org/10.1186/s13015-024-00266-2>.
  The source explicitly distinguishes theoretical identifiability from signal
  obscured by noise; it does not provide the rare-route family or its rates.
- Pardi and Scornavacca, *Reconstructible Phylogenetic Networks: Do Not
  Distinguish the Indistinguishable* (2015),
  <https://doi.org/10.1371/journal.pcbi.1004135>.
  Consecutive reticulations can produce exact indistinguishability and motivate
  canonical networks. That qualitative obstruction is credited. Here the two
  specified alternatives have different displayed trees and different quartet
  probabilities, and the quantified problem is finite-data distinguishability.
- Frohn et al., *Bounds on the Sequence Length Sufficient to Reconstruct Binary
  Level-1 Phylogenetic Networks Under the CFN Model* (2026),
  <https://doi.org/10.1007/s00026-026-00830-0>.
  Provides finite sequence recovery guarantees for level-1 networks. It does
  not establish this within-one-blob high-level lower bound.

Searches included combinations of “phylogenetic network”, “sample
complexity”, “exponential”, “reticulation”, “rare”, and “lower bound”, and
the source's current related literature. No matching quantitative family
was located. This is a documented search, not a guarantee of publication
novelty or author endorsement.

## Boundaries and remaining work

- The two alternatives have the **same star tree of blobs**. This is not a
  lower bound for learning the tree of blobs.
- Stacked reticulations are allowed. The construction is not tree-child.
- The alternatives are known parameter points. General identifiability of the
  full topology/parameter class is not asserted.
- The fixed-quartet `4^r` rate does not apply automatically to the whole quartet
  table. No matching full-NMSC-data upper bound is established.
- Extending the barrier to stack-free or tree-child classes, exploiting all
  quartets jointly, and several samples per hybrid-descendant taxon remain open.
- The continuous coalescent and sequence processes are not implemented in Lean.
  The explicit graph/route/contraction calculations and finite conditional
  decision theorem are the formal objects.
- Lean compilation, executed axiom audit, Comparator/NanoDa, human review and
  external Palomar submission remain pending.

The broad catalogue question remains **partial**.

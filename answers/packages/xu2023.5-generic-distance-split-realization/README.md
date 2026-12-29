# Distance split trees of phylogenetic networks

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Research context](RESEARCH.md) · [Lean targets](lean/palomar/DistanceSplit/Challenge.lean) · [Proof map](docs/FORMALIZATION.md) · [Local checks](SUBMISSION.md)

A binary level-three network disproves [Xu and Ané, Conjecture 9](https://doi.org/10.1007/s00285-022-01847-8). The distance split tree of its average distances contains the split $abcd \mid ef$. Every switched-tree mixture with a bridge at that split satisfies a linear inequality, and the [explicit distance table](lean/DistanceSplit/BridgeDefs.lean) violates it. No network with the same taxon distances can have that bridge, even at higher level. A realization with the bridge would incur uniform error at least $1/11$ in the units of the example.

The witness works both with positive lengths throughout and with zero hybrid lengths. The [independent checker](checks/bridge.py) enumerates parent choices, computes paths in undirected trees and tests the compatibility filter. [Rasschaert's abstract](https://doi.org/10.2139/ssrn.7292396) announces a level-five example using a pentagonal inequality. The network and compatible-cut proof here are self-contained.

## Generic realization

For every fixed binary topology and every choice of positive tree lengths and nonnegative hybrid lengths, the distance split tree equals the reduced tree of blobs outside a null polynomial exception in the inheritance probabilities. Shrinking degree-two blobs gives a realization of no greater level. If each quartet displays at most two topologies, the result holds at all interior inheritance parameters.

## Verification scope

The draft is AI reviewed and Lean verified within the [formalization map](docs/FORMALIZATION.md). Lean proves the switched-tree obstruction and quantitative bound, checks the witness, and establishes quartet agreement, the separator invariant, polynomial nonvanishing, full measure and the deterministic error threshold. The paper interprets these statements for semidirected networks using the cited graph results. The [metadata](lean/palomar/DistanceSplit/formalization.yaml) records that boundary.

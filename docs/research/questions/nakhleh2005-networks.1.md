# Counting distinct trees and clusters in a phylogenetic network

Descendant-set keys enumerate the distinct rooted trees and nonempty proper clusters of a network. On binary temporal tree-child inputs, r reticulations give 2^r trees. Counting distinct proper softwired clusters is #P-complete even for temporal normal inputs of reticulation depth at most two. On general binary networks the cluster count is #·NP-complete, even for temporal inputs without reticulation stacks and with reticulation depth at most three.

The counts identify rooted trees up to label-preserving isomorphism and clusters by their taxon sets. The unrestricted convention prunes dead ends and suppresses unary vertices. Including the full cluster adds one. The unrestricted tree count is #P-hard and in #·NP. Its exact enumeration does not require a tighter complexity classification.

[Paper](../../../answers/packages/nakhleh2005-networks.1-softwired-cluster-counting/docs/paper.pdf) · [Proof map](../../../answers/packages/nakhleh2005-networks.1-softwired-cluster-counting/docs/FORMALIZATION.md)

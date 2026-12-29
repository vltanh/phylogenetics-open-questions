# Exact QS-Net split weights by sparse enumeration and shared restrictions

Given nonnegative sextet weights on n taxa, QS-Net's positive 3|4 weights can be streamed in O(n+s+s(n−6)) expected operations and O(n+s) working space for s active six-taxon supports. A binary alignment can force every septet weight to be positive. The positive full splits with both sides of size at least four are bounded by ten times the number of quadruples on n−3 taxa. Sharing restrictions to eight taxa computes the full weights with both sides of size at least three in O(n⁸) arithmetic and indexing operations and O(n⁷) space.

The algorithms evaluate the published weight formulas before filtering. Alignment initialization of length L costs at most O(Ln⁶) additional work. The sparse bound uses dictionaries. The dense bound uses indexed weights and unit arithmetic, with separate accounting in the paper for the smaller sides. The results concern exact evaluation and asymptotic resources. They do not establish a practical crossover or statistical consistency.

[Paper](../../../answers/packages/qs-net.1-sparse-septet-evaluation/docs/paper.pdf) · [Proof map](../../../answers/packages/qs-net.1-sparse-septet-evaluation/docs/FORMALIZATION.md)

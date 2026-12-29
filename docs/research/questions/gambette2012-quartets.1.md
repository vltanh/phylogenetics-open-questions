# A linear-space quartet oracle for unrooted phylogenetic networks

For a binary unrooted phylogenetic network of input size N on n taxa, a linear-time, linear-space index answers quartet queries in constant time. Explicit enumeration takes O(N + n⁴) time uniformly in the level. The input term is necessary even at level two.

The deterministic word RAM bound includes reading the graph. The index gives the requested fourth-order listing time after preprocessing. The reference implementation uses slower cut searches and navigation tables.

[Paper](../../../answers/packages/gambette2012-quartets.1-quartet-oracle/docs/paper.pdf) · [Proof map](../../../answers/packages/gambette2012-quartets.1-quartet-oracle/docs/theorem-map.tsv)

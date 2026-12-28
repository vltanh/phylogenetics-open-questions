# Biconvex recognition and minimum vertex cover from lists, matrices and intervals

Ordinary adjacency lists give linear time in the input size for biconvex recognition and minimum cover. Dense lists force quadratic cost in the vertex count for both tasks, even with all degrees given. The recognition bound allows sorted lists. The cover bound uses unordered lists of connected biconvex graphs. One given column order with row endpoints supports both tasks in vertex-linear time.

Each list probe reads a neighbor by position on either side. The cover lower bound for lists assumes arbitrary list order without adjacency tests. Entry lower bounds use individual cells without degrees or the exact edge count. Randomized trees use finite seeds and per-input error. Endpoint algorithms take the interval representation as input.

[Paper](../../../answers/packages/gusfield2004-optimal.1-biconvex-input-models/docs/paper.pdf) · [Proof map](../../../answers/packages/gusfield2004-optimal.1-biconvex-input-models/docs/FORMALIZATION.md)

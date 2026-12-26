# Terminal-planar inference from triplets and trees

A fixed leaf order admits a binary terminal-planar network that displays every rooted binary tree with interval clades. Complete trees on common taxa admit polynomial-time recognition by consecutive ones. For positive triplet data, the exact criterion is nonbetweenness. A subset algorithm optimizes nonnegative triplet weights and returns an order and network drawing. [Manuscript](docs/paper.pdf)

Lean verifies the equivalence between nonbetweenness and the rooted triplet condition, the relation to interval clades, and the outgroup accounting of weighted loss. The graph construction, boundary-order necessity and complexity results are proved in the manuscript. [Proof scope](docs/REPORT.md) · [Source archive](palomar-source.zip)

Run `python checks/verify.py` to check the drawing coordinates, tree routes, complete-tree ordering, and weighted optimization. Run `python checks/draw.py A B C D` to produce the network and drawing coordinates for a specified order. The C++ solver takes triplets as three integer labels per line, with the outgroup last.

```sh
g++ -O3 -std=c++20 checks/distinct.cpp -o distinct
./distinct < triplets.txt
```

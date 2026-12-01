# Terminal-planar inference from positive triplets and complete trees

A fixed leaf order admits one straight-line binary network that displays every full rooted tree respecting that order. Exact inference on triplet data reduces to deciding, or optimizing, which outgroups are outside their paired leaves. Complete trees on common taxa instead admit polynomial-time reconstruction by ordering their clades.

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Source audit and checks](docs/REPORT.md) · [Standalone Palomar metadata](lean/palomar/TerminalTriplets/formalization.yaml)

```shell
python3 checks/verify.py
python3 checks/draw.py A B C D
g++ -O3 -std=c++20 checks/distinct.cpp -o distinct
./distinct < triplets.txt
python3 checks/obstructions.py level2yeasts_triplets.txt
```

Each triplet line contains three integer labels, with the outgroup last. The C++ solver deduplicates observations and supports up to 22 observed labels. It returns an optimal score and order. Pass that order to the drawing command to obtain JSON with arcs, leaf labels, and integer coordinates. Python also provides `best_order(n, observations)` for nonnegative weighted requests and `full_tree_order(n, clusters)` for explicit clades on the same leaf set. All four Lean proof targets are unfinished. Lean compilation is deferred.

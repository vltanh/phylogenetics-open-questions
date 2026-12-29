# Finite path cores and infinite distance fibres

For a level bound \(k\geq 3\), the classifier takes an observed shortest-distance matrix or complete path-length multisets for a simple unweighted binary network. It counts the distinct saturated path cores up to label-preserving isomorphism, or detects an unsaturated core and returns `"infinite"`. The network class permits cut edges with a leaf-empty side. [Question and network model](https://doi.org/10.1016/j.aam.2020.102075)

Each demanded path is described by its consecutive positions. Identify internal positions across paths, retain only degree-bounded candidates and recompute the whole observation. An unsaturated core can be completed by a pendant attachment without changing any observed simple path. Saturated cores are full realizations. The manuscript gives polynomial-size ambiguity certificates for shortest distances and for full observations given as expanded multisets. The general classifier enumerates finitely many gluings and can take exponential time. [Proof](docs/paper.pdf)

```sh
echo '{"n":2,"k":3,"mode":"full","rows":[[2]]}' | python checks/fibres.py
python -B checks/verify.py
```

Rows follow lexicographic order on the unordered label pairs. Set `"exact": true` to restrict the competitors to maximum blob rank exactly \(k\).

Lean verifies the positive-length path-position bound, closure of saturated connected subgraphs, exclusion of visits through a pendant socket on simple leaf paths, and the finite completion-order estimate. The graph construction and classification proof are given in the manuscript. [Verification scope](docs/AUDIT.md) · [Source archive](palomar-source.zip)

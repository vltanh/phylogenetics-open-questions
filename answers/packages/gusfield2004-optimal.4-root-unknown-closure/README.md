# Root-unknown galled-tree reconstruction

Catalogue question `gusfield2004-optimal.4` asks for a polynomial-time algorithm
that finds an optimal galled-tree when one exists. Gusfield (2005) gives an
`O(nm+n³)` algorithm whose optimum is global over the infinite-sites networks
considered in the paper, including competing networks with multiple crossovers.
When a galled-tree exists, the optimum equals the number of nontrivial
components of the four-gamete incompatibility graph.
[Journal article](https://doi.org/10.1016/j.jcss.2004.12.009) · [Technical report, Theorems 2.2, 2.4 and 3.6](https://csiflabs.cs.ucdavis.edu/~gusfield/unrootedform.pdf)

Gusfield also describes the simpler `O(n²m+n⁴)` scan of observed roots after
Theorem 2.2. The [research note](docs/paper.tex) spells out the finite
optimization proof for that scan. The [Lean proofs](lean/RootUnknown/Main.lean)
treat fixed-root solver correctness, existence of a sufficient observed root, and
existence of a globally optimal galled-tree as explicit hypotheses. The network
theorems and running-time analysis come from the cited literature.

All three formal targets passed the pinned Lean build, local axiom audit, and
Lake Comparator with its default Lean kernel. See the [audit](checks/AUDIT.md)
for verification scope and reproduction commands.

```sh
cd lean
lake exe cache get
lake build
```

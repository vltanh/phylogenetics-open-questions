# Frontier minima and edge minima in circular split graphs

**Claimed. AI reviewed and Lean verified.** [NANUQ, discussion after Corollary 31](https://doi.org/10.1186/s13015-019-0159-2) asks whether frontier minimality is equivalent to minimizing the total number of edges among split graphs with parallelogram faces, and how unique a frontier minimum can be.

A level-one five-cycle gives a counterexample within the quadrangular class. With $a$ below the hybrid, the cycle has split sides $ab$, $abc$, $bc$ and $bcd$. The [drawings](docs/paper.pdf) have frontier size 13, the minimum. Their total sizes are 15, 17, 19 and 21. A new parallelogram on two compatible colours replaces two frontier edges by two others. Each construction preserves the split distances between **all** vertices.

On $6k$ taxa the hexagon construction gives at least $3^k$ distinct labelled frontier minima. At least $2^k$ of them also minimize total edges in the quadrangular class. This family concerns general circular systems. The separation on five taxa uses a level-one network.

## Proofs and checks

- [Paper](docs/paper.pdf), [TeX](docs/paper.tex) and [proof map](docs/FORMALIZATION.md)
- [Split graphs](lean/SplitHexagon/Patches.lean), [shortest walks](lean/SplitHexagon/Geodesic.lean), [repeated blocks](lean/SplitHexagon/Bouquet.lean) and [minimum bounds](lean/SplitHexagon/Criteria.lean)
- [Independent face walks and distances](checks/strict.py) and [verification commands](VERIFICATION.md)
- [Challenge](lean/palomar/SplitHexagon/Challenge.lean), [Solution](lean/palomar/SplitHexagon/Solution.lean) and [Comparator](lean/palomar/SplitHexagon/comparator.json)

The formal bounds use [lean4-nanuq](https://github.com/formal-phylogenetics/lean4-nanuq/tree/77547226704aebc0654c8eb269e627c98b71276f). Lean checks finite certificates for the drawings and proves shortest-path and counting statements. The geometric interpretation of the certificates, including the placement of the blocks in the plane, is in the paper.

The-Anh Vu-Le directed the work. The three-rhombus flip is classical.

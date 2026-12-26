# Canonical level-one displays of binets

A compatible thin collection of binary level-one binets has a level-one display that commutes with taxon relabeling when ordinary multifurcations are allowed. A binary level-one display preserves a specified group of input symmetries exactly when the group has power-of-two order. The minimum orbit of a binary display under input symmetries has size equal to the odd part of the group order. The all-tree profile on three taxa obstructs a universal binary choice. [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex)

Van Iersel et al. ask about a canonical display in Section 8. Their Theorems 2 and 3 and Huber et al.'s Theorem 1 give polynomial-time binary level-one displays. Here canonicity means commutation with every relabeling up to a leaf-labelled isomorphism. For dense profiles the unique directed-cograph cotree also gives an equivariant multifurcating display through unordered forks and intrinsically ordered triangle chains. [Original question](https://doi.org/10.1007/s11538-017-0275-4) · [Prior construction](https://doi.org/10.1007/s00453-015-0069-8) · [Cotree decomposition](https://doi.org/10.1007/s00285-016-1084-3)

## Executable reference

`canonical(taxa, observations)` in [canonical.py](canonical.py) returns a network expression or `None` for incompatible input. Taxon labels are hashable. An observation is `('T', x, y)` or `('R', x, y)`, with the second label below the reticulation in the latter. Supply each observed pair once. `digraph(expression)` expands the expression into a root, adjacency dictionary and leaf map. The executable constructs the multifurcating display. The manuscript proves the existence of equivariant binary refinements for power-of-two groups.

```sh
python -B checks/verify.py
python -B checks/package.py --check
```

The finite checks exhaust the thin profiles on four taxa against binary fork and triangle networks. They verify graph restrictions, taxon relabelings and minimum orbit sizes. A directed-chain fixture exercises graph expansion beyond the Python recursion limit.

## Lean scope

The [Lean project](lean) verifies the root-preserving automorphism bound for reachable graphs of outdegree at most two, the induced leaf-symmetry bound, the three-taxon obstruction and odd-part divisibility of each binary orbit. A binary level-one display that lifts a supplied Sylow subgroup attains the minimum orbit. The multifurcating construction, graph restriction pair laws and existence of the required equivariant refinements are manuscript results. [Challenge](lean/palomar/CanonicalBinet/Challenge.lean) · [Solution](lean/palomar/CanonicalBinet/Solution.lean) · [Comparator](lean/palomar/CanonicalBinet/comparator.json)

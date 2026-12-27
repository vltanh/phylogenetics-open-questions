# Counting distinct displayed trees in a tree-child network is #P-complete

Research draft for [semple2026.1](../../../questions/semple2026.1.json). Exact counting is #P-complete under polynomial-time oracle reductions even for triangle-free, partner-free binary tree-child networks in which every reticulation has a leaf child.

For a simple graph on $m$ vertices, the network with $q$ connector reticulations and padding parameter $K$ has the count $2^{m+q}I_G(-2^{-K})$. The parameter $K$ is at least two and exceeds the maximum degree. At $K=m+2$, signed radix extraction recovers the entire independence polynomial using one exact count.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source audit](SOURCE_AUDIT.md) and [credits](docs/CREDITS.md)
- [Python reduction](checks/reduction.py) and [switching checks](checks/verify.py)
- [Lean proofs](lean/DisplayCount/Main.lean) and [Palomar metadata](lean/palomar/DisplayCount/formalization.yaml)
- [Standalone source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS)

## Verification

Run with Python 3.10 or newer and the pinned Lean toolchain.

```sh
python3 checks/verify.py
python3 checks/reduction.py build 2 '[[0,1]]'
python3 checks/reduction.py decode 2 5 112
(cd lean && lake build && lake env lean scripts/Audit.lean)
(cd submission && sha256sum -c SHA256SUMS)
```

The example builds the padded single-edge graph and decodes its displayed-tree count of 112. The executable checks cover the network structure, shortcuts, switching fibers, count identity, and signed radix decoding.

Lean models a display as the hierarchy of labelled leaf clusters. It proves the fiber cardinality given the active-choice projection, sums pairwise disjoint fibers, expands the local choice products, evaluates the independence polynomial from the common-event counts, and recovers graph coefficients from an exact count satisfying the identity. The manuscript gives the gadget properties, rooted-triple distinction of switches, graph-specific event counts and the complexity proof.

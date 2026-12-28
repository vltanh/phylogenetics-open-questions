# Pointwise identification of level-one networks under GTR

**Claimed** for [brits2026.2](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions/brits2026.2.json). The stationary displayed-tree model uses one irreducible reversible rate matrix per network, positive branch lengths and independent parental choices of positive probability. The alphabet has at least three states. A competing network may use a different generator.

Within binary semi-directed level one, the population law determines the topology at every parameter point, up to reticulation placement within triangles. The location of each triangle is identified. In particular, every network with a cycle is separated from every tree in this class.

The conclusion extends to edge-specific reversible transitions with a common stationary law and eigenbasis within each network. All nonconstant eigenvalues must lie strictly between zero and one. The competing networks can use different bases, even when every observed pair has repeated eigenvalues.

The same claim fails for networks of unrestricted level. A level-two theta and a triangle have identical leaf-pattern laws under the same F81 generator, with positive lengths and equal inheritance weights. This holds for arbitrary positive stationary frequencies and persists under common attached subtrees.

## Results and scope

The [paper](docs/paper.pdf) and [source](docs/paper.tex) derive the cut test from a four-leaf conditional law. Even when the three disjoint pair products tie in every mode, a crossed cut would force incompatible normalized trinet tensors. The [proof map](docs/FORMALIZATION.md) identifies the Lean declarations and their model assumptions.

The main Lean theorem uses the ordinary-state restrictions of a tree of sectors. Its input contains the pruned mixture laws and a spectral representation of each reversible generator. The paper derives these restrictions from a graph and the spectral representation from a generator. Lean proves the common basis transfer, basis invariance of the local tests, reconstruction of internal incidences and the exact overlap identity for arbitrary port messages.

## Reproduce

```sh
python3 -B checks/verify.py
python3 -B checks/network.py
python3 -B checks/rotation.py
cd lean
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
lake env lean -DwarningAsError=true ../checks/Examples.lean
```

The [verification guide](docs/VERIFICATION.md) covers Comparator, schema checks, proof routes and archive verification. The [source analysis](docs/RESEARCH.md) explains the question and the distinction between the GTR substitution model and coalescent sequence models. See the [Lean project](lean/README.md), [source bundle](GTRQuarnets-source.tar.gz) and [complete package](submission.zip).

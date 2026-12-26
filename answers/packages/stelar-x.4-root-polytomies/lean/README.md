# Lean formalization

The finite rooted-tree model distinguishes the synthetic leaf using `Option X`. Leaf paths determine the displayed rooted triplets. Lean proves both score offsets, invariance of binary-node emissions on original taxa, and the unique full lifted root split. The local search optimization and the software implementation appear in the manuscript and release checks.

```sh
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/RootPolytomy/comparator.json
```

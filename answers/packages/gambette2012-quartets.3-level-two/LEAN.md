# Lean scope and standalone replay

`QuartetTheta.Transport` uses walks in complementary vertex sets to represent a quartet. Any witnessing walks can be shortened to paths within those same sets. The two-terminal replacement theorem contracts a connected gadget to an edge and lifts an edge traversal back through the gadget. The diamond theorem specializes this to a literal copy of \(K_4\) with the port edge omitted.

`QuartetTheta.Templates` uses the arm display rule to prove the six-anchor cell multiplicities, the seven-label template's minimum multiplicity and unique accepting insertion, and the variable-pair constraint in either arm order. The proofs of the graph-level arm display rule, the complete uniqueness classification and both directions of the arbitrary-input reduction are in [README.md](README.md).

Run from `lean/`.

```sh
lake build
lake env lean scripts/Audit.lean
```

The archive contains the pinned Lake manifest, both Python oracles and the Challenge and Solution modules. The Comparator configuration is `palomar/QuartetTheta/comparator.json`. The external kernels use the executables `nanoda_bin` and `con-ron --verified --jobs=1` from the pinned Lean toolchain. From a fresh extraction, verify the internal `SHA256SUMS` and run the same Lean commands at the archive project root. The package script generates the archive and its detached checksum.

```sh
python scripts/pack.py
```

# UPGMA guide ties and final alignment stability

**Partial answer to `boyce2015.2`.** For exact UPGMA with symmetric rational distances, one trace tests guide uniqueness by strict comparison with every incident pair. For a total progressive rule preserving each child profile, all runs agree exactly when each reachable minimum merges the corresponding restrictions of a reference alignment only into its parent restriction. Runs with both different guides and different outputs exist exactly when both tests fail.

The result applies to exact UPGMA and local rules preserving child alignments, including deterministic rules and sets of optimal paths. It considers all legal minimum choices. Input permutations in a particular implementation may realize fewer choices. Refinement that realigns existing columns, asymmetric distances and other guide algorithms remain outside scope.

## Tests and witnesses

The guide test compares each selected minimum with the other pairs sharing a block. It permits disjoint tied minima. A conflict yields legal traces with incompatible clades.

If the input includes sequences, the alignment test computes one output and restricts it to the blocks of every reachable merge. The first differing optimum produces a complete alternative alignment. Subsequent merges preserve the conflict. The search visits each reachable partition at most once and can take exponential time.

`stable` means that all allowed guides and all maximizing profile paths yield identical labelled rows. The field `distinct_guides_and_outputs` requires witnesses differing in both respects. A path tie can create different alignments on a unique guide. The example matrix has a tie produced by averaging, yet its supplied sequences give a stable alignment.

## Reproduction

Use a symmetric nonnegative matrix of integers or rational strings with zero diagonal and optionally one ungapped string per row. The detector starts from singleton blocks. The alignment score sums across all pairs of rows in different child profiles. Matches score 1, mismatches and double gaps score 0 and residue-gap pairs score −1, including terminal gaps.

```sh
python checks/detect.py checks/example.json
python checks/verify.py
python checks/profile_witness.py
python lean/scripts/sync_palomar.py --check
python checks/package.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/GuideTies/comparator.json
```

The metadata check uses PyYAML and jsonschema. See the [paper](docs/paper.pdf), [source](docs/paper.tex), [theorem map](docs/theorem-map.md), [verification](VERIFICATION.md) and [literature](RESEARCH.md).

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. Lean proves the guide criterion, the finite alignment obstruction, recovery of profiles by row restriction, the equivalence for all reachable ordered minima and the criterion for unequal alignments on distinct hierarchies. The search over partitions, optimal-path dynamic program and resource bounds are implementation arguments.

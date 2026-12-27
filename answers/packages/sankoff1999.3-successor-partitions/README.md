# Partition and quartet decompositions of breakpoint invariants

Möbius inversion expresses the equal-input successor law in forest-partition coordinates. With at least as many states as leaves, the missing forest partitions index a complete linear invariant basis. A subtree recursion calculates the forest weights. The quartet tests require at least four states and recover the population binary topology when every matching quartet contrast has positive expectation.

The reference code takes consecutive integer leaf labels starting at zero. Supply exact rational retentions for weighted trees. The signed circular-order input uses a common gene set with \(2g-2\) successor states for \(g\) genes, and quartet reconstruction takes a complete table of chosen binary splits. The empirical contrasts are separate from the population guarantee.

- [Manuscript](docs/paper.pdf), [TeX](docs/paper.tex), and [sources](docs/sources.md)
- [Exact replay](checks/verify.py), [reference output](checks/results.json), and [independent Markov and forest checks](checks/independent.py)
- [Lean claim map](docs/CLAIM_MAP.md), [standalone source archive](palomar-source.zip), and [SHA-256](palomar-source.zip.sha256)

```sh
python3 -B checks/verify.py | diff -u checks/results.json -
python3 -B checks/independent.py
python3 -B checks/package.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/SuccessorPartitions/comparator.json
```

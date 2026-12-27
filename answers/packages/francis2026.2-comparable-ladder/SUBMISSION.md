# Reconstruction from displayed rooted triples

[The manuscript](docs/paper.pdf) addresses Section 7, question (i) of [Francis and Semple](https://doi.org/10.1007/s00285-026-02483-2). The reconstruction class allows comparable near-siblings and excludes near-stacks and incomparable near-siblings.

The source archive contains the [Lean project](lean/README.md) and manuscript. In the full package, run the following commands from the package root.

```sh
python3 -B checks/verify.py --census 6
(cd lean && python3 -B scripts/package.py --check && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/comparator.py lean
```

The [proof map](docs/FORMALIZATION.md) links the [independent statements](lean/palomar/ComparableLadder/Challenge.lean) to the library. The [Comparator configuration](lean/palomar/ComparableLadder/comparator.json) specifies the targets. The executable checks include a comparison with explicit switchings and a family of networks with chains of comparable near-siblings.

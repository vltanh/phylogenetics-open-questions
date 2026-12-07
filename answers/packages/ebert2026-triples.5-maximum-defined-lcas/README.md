# Maximizing unique pairwise ancestors in networks with triple constraints

This package addresses `ebert2026-triples.5`. The paper proves that it is NP-complete to decide whether a network can satisfy the required and forbidden triples while leaving at most a given number of leaf-pair LCAs ambiguous. This holds for rooted and anchored triples, even when agreement is feasible and some ambiguity is unavoidable. The reduction preserves the exact minimum omission count from Vertex Cover.

The paper also gives a constructive least-preorder feasibility test and an exact optimization algorithm that branches on minimal conflicts among pairs appearing in forbidden triples.

- [Paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source audit](SOURCE_AUDIT.md)
- [Exact optimizer](checks/solve.py) and [independent checks](checks/verify.py)
- [Lean definitions](lean/MaximumDefinedLCAs/Defs.lean) and [Lean proofs](lean/MaximumDefinedLCAs/Main.lean)
- [Standalone Palomar source archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

Run `python checks/solve.py input.json` with the following input structure.

```json
{
  "leaves": ["a", "b", "c"],
  "required": [["a", "b", "c"]],
  "forbidden": [["a", "c", "b"]],
  "anchored": false
}
```

Each triple lists the two close leaves first. In anchored mode the first leaf is the anchor. A feasible result gives the optimum number of unique pairs, the omitted pairs, and a witness network as numbered edges directed from parent to child. An inconsistent input returns `{"feasible": false}`.

Run `python checks/verify.py` for exact cover-gadget and independent leaf-cluster comparisons. Lean checks preorder necessity, the finite conflict criterion, and the reduction from a network witness to a cover within budget. The witness constructions and complexity bounds are manuscript results.

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/MaximumDefinedLCAs/comparator.json
```

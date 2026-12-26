# Lean verification

The Lean project proves positivity and row normalization for the transition table, finite path reversal and normalization, gap-count and homology-weight symmetry, the reversible letter identity, the arm-swap involution and the bridge-factor cancellation. See the [proof map](docs/paper_routes.tsv) for corresponding manuscript statements.

Partition of words by their emitted homology and the product factorization by inter-match intervals are manuscript arguments. Reference checks exercise the forward and traceback recursions, tree compatibility, residue pruning and the NNI move. Full tree probability, continuous proposal measures and complexity are manuscript claims.

From the extracted archive, use the pinned Lean 4 and Mathlib project.

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

The [Comparator configuration](lean/palomar/CriticalFID/comparator.json) selects declarations from the Challenge and the proved Solution.

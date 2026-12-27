# Verification and formal scope

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

## Endpoint laws

The dynamic program retains every ordered endpoint pair with minimum total cost. Message clipping preserves the minimizing comparisons. A penalty for changing an observed leaf exceeds the cost of repairing it, so every optimum satisfies the hard observation constraints. This applies when the distinguished edge has a leaf endpoint. A finite pushforward of the full history weights then gives the score and pair distribution.

The marked identity uses a supplied weight for each mutation count and endpoint pair. It is coefficientwise. Deriving these weights from a continuous time chain and controlling the tails of a truncated law require additional analysis.

The tests in `checks/verify.py` enumerate histories and assignments independently. Run `python3 lean/scripts/sync.py --check` to compare the generated theorem signatures with the source. The [comparison settings](lean/palomar/EdgeLaws/comparator.json) identify the registered targets.

## Paper-to-Lean map

| Paper | Lean |
|---|---|
| Theorem 1, exact joint law | `edge_law_hard_exact` |
| Lemma 2, clipped scores and complete pair support | `normalized_edge_exact`, `message_normalize` |
| Lemma 3, exhaustive ancestral assignment semantics | `compute_correct` |
| Lemma 4, hard observations via repair | `global_repair_bound`, `hard_minimum_eq`, `hard_pairs_eq` |
| Lemma 5, finite distribution pushforward | `table_correct` |
| Corollary 6, supplied marked kernels | `marked_edge_law_exact` |

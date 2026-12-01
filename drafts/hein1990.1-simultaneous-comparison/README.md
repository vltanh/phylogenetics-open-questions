# Simultaneous edit comparison of sequence graphs

**Claimed for `hein1990.1` in Hein's unit-edit model.** Given k nonempty sequence DAGs, the algorithm returns the minimum sum of edit distances from one center to the k path languages, and a DAG spelling every optimal center. For two graphs these are Hein's between strings. For three or more graphs the objective performs one simultaneous local star comparison. Global optimization over an entire progressive tree remains a separate problem.

The graph has at most the product of the input vertex counts. Computing it takes polynomial time for fixed k. If k is supplied as input, even binary deterministic width-two graphs of equal depth can encode the exact number of false clauses of every Boolean assignment. The zero-cost feasibility case has prior automata-intersection reductions. Preserving positive assignment costs rules out every fixed multiplicative approximation on positive optima unless P equals NP.

[Paper PDF](docs/paper.pdf) · [LaTeX source](docs/paper.tex) · [Literature and credits](docs/CREDITS.md)

## Implementation

`checks/compare.py` accepts topologically numbered, letter-labelled DAGs. The function `compare(graphs, alphabet)` returns the optimum and an output graph with the same data format. The input alphabet must contain every edge label. A stop at an optimal state may coexist with optimal outgoing transitions. The `words()` method enumerates distinct accepted words and can take exponential time.

Run `python3 checks/verify.py`. The tests compare both the entire output language and its cost on 84 graph tuples with up to three inputs, and compare 155 encoded Max-SAT instances against truth-table enumeration.

## Lean and Palomar

The twelve local solution declarations compiled with Lean and Mathlib v4.36.0. The axiom audit passed for 177 declarations. The benchmark's intentional holes occur in the challenge. Independent external-kernel comparison is pending.

| Paper | Lean declarations |
| --- | --- |
| Theorem 1, attained joint distance | `blocks_iff`, `joint_iff`, `joint_minimum` |
| Theorem 2, acyclic graph for optimal centers | `progress_rank`, `optimal_reduced` |
| Theorem 3, exact assignment cost and all minimizing centers | `clause_graph`, `clause_distance`, `score_assignment`, `wrong_length`, `optimum_iff`, `zero_iff` |
| Theorem 4, positive-optimum gap | `positive_gap` |

The constructive cost identity and minimizer correspondence are the formal reduction. The paper gives the graph sizes, shortest-path complexity and the consequences for polynomial-time decision and approximation using standard 3-SAT hardness. Run `lake build` and `lake env lean scripts/Audit.lean` in `lean/`. [Challenge](lean/palomar/StarGraphs/Challenge.lean), [solution](lean/palomar/StarGraphs/Solution.lean), [registry metadata](lean/palomar/StarGraphs/formalization.yaml).

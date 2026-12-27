# Perfect phylogeny in time linear in the number of characters

[Theorem 5](docs/paper.pdf) answers [kannan1992.2](../../../questions/kannan1992.2.json) and [kannan1994.1](../../../questions/kannan1994.1.json). The input is a complete matrix of unordered states on \(n\ge3\) labelled taxa with \(k\ge1\) characters and at most \(r\ge2\) states per character.

The constructor runs in \(O(r^5 4^r n^2 k)\) word operations, hence \(O(r^{r-2} n^2 k)\). Theorem 2 selects \(O(r^5 n)\) original columns that preserve every possible binary solution. The reduction branches on shared states of a base character. Theorem 3 tests which partitions can be realized together using a table of proper clusters. The proof of the running time uses direct addressing. The Python implementation uses hash tables.

Theorem 6 factors the number of compatible unrooted binary topologies over the tree forced by the binary characters. The counting algorithm takes \(O(n^2 k+\sum_v3^{d_v})\) arithmetic operations for internal degrees \(d_v\). This cost can be exponential in the number of taxa when no binary split is forced.

## Construction and counting

Entries in `columns` are state sequences in taxon order. Use integer state identifiers. A tree is a nested pair on the taxa other than zero. Attach taxon zero to its root to obtain the unrooted topology. A `null` tree means the input is incompatible. The counter returns the count and a witness.

```sh
echo '{"n": 5, "columns": [[0,0,1,1,2],[1,1,0,0,0]]}' | python3 -B checks/construct.py
echo '{"n": 5, "columns": [[0,0,1,1,2],[1,1,0,0,0]]}' | python3 -B checks/backbone.py
python3 -B checks/verify.py --exhaustive
tectonic -X compile docs/paper.tex
```

The verifier scores every labelled binary topology by Fitch parsimony for small profiles. It compares both witnesses and the count, tests all cuts against the retained columns, and exercises overlapping cell patterns, repeated columns, incompatible data and profiles without a binary backbone.

## Formal correspondence

Lean proves the binary edge criterion, preservation of all cuts and topologies with the stated size bound, the proper-cluster and remainder recurrences, the pair test, crossing vector identity and the numeric time estimates. It proves the rejection, product, assembly, representative pair and subset counting results for the backbone. The paper supplies graph interpretations, data structures, word costs, ancestral labelling and the correspondence to Python.

| Paper | Lean |
|---|---|
| Lemma 1 | `Convex` asks for a leaf-consistent assignment with one fewer change than observed states. `binary_edge_criterion` characterizes that score by `Allowed` on clades oriented away from the outgroup. |
| Theorem 2 | `spans` represents a family of cuts by taxa meeting all membership patterns. `budget_parts` and `by_patterns` give the branching and terminal bounds. `compress_columns` and `preserve_topologies` give exact preservation. |
| Theorem 3 and Lemma 4 | `viable` tests rooted binary shapes with legal clades. `component` means a minimal nonempty aligned subset. `proper_recurrence`, `remainder_criterion` and `table_root` justify construction. `pair_test` and `residual_vector` justify the tests on crossings. |
| Theorem 5 | `polynomial_time` and `uniform_time` bound the arithmetic expression for the operation estimate. |
| Theorem 6 | `reject_crossing`, `factor_refinements` and `assemble_witness` use unions of child blocks for local cuts. Each child is ordered by its least taxon. The parent port is implicit. |
| Section 6 | `fans_detect_cut` and `count_forks` justify pooling pairs and counting each unordered fork once. The code chooses by mask order. The theorem chooses the side containing a designated port. `local_work_bound` and `degree_alphabet_bound` give the numerical estimates. |

[Solution](lean/palomar/BackboneDegree/Solution.lean) gives the registered statements. Challenge has independent placeholders for comparison. The axiom audit checks the proof library and Solution.

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

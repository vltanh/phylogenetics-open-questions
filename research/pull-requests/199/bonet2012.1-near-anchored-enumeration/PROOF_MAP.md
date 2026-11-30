# Paper / Lean / executable correspondence

All Lean references below are source-reviewed drafts, not compiled proofs.

| Paper claim | Library declarations | Exact scope |
|---|---|---|
| Lemma 1 | `pairCut_iff_two_triples`, `quartet_iff_two_branches`, `anchor_reduction` | Actual descendant clusters of literal binary trees; cluster laminarity is proved. |
| Theorem 2 | `satisfies_iff_branch`, `feasible_iff_branch`, `branch_oracle_correct`, `branch_count`, `branch_size` | Literal feasibility equivalence, at most two triples per exception, exactly `2^k` assignments; oracle validity is restricted to distinct labels within the fixed taxon set. |
| Lemma 3 | `Tree.inserted_leaves`, `Tree.inserted_leafCount`, `Tree.insertion_count`, `Tree.prune_inserted`, `Tree.inserted_legal`, `Tree.inserted_canonical`, `Tree.insertions_nodup`, `Tree.insertion_parent_unique` | Recursive incoming-edge insertions, including above the root; the prune inverse and unique parent are proved directly. |
| Theorem 4 | `extensions_nodup`, `prefix_oracle_correct`, `enumerate_exact`, `all_solutions` | The implementation's actual `2^k` query plus full prefix triples is a valid pruning test; every actual canonical solution appears exactly once. Two explicit classical background interfaces remain as hypotheses. |
| Corollary 5 | `two_output_classification`, `another_solution_prefix` | Zero/one/several solutions and finite exclusion sets. |
| Section 4 | `delay_arithmetic` | Only the arithmetic implication from a bound on visited nodes and per-query work is formalized. The depth-first traversal bound, BUILD running time, storage accounting and Python-to-Lean correspondence are source-reviewed prose/checks. |

## Published interfaces exposed in the theorem

1. `CorrectRootOracle oracle X`: for **proper triples** on `X`, the Boolean oracle succeeds iff a canonical legal binary tree displays them. Aho et al. (1981) supply the compatibility algorithm; deterministic binary refinement and child ordering preserve displayed triples. The formal theorem does not assert correctness for malformed/out-of-universe triples.
2. `RootedPrefixProperty`: for an admissible canonical prefix and increasing pending labels, a canonical full tree displays every prefix triple iff it is obtained by those literal insertions. This is the conventional combination of full rooted-triple identification, restriction and reverse leaf deletion. The paper states the same interface. It is not proved in this draft and is not installed as a custom axiom.

`CompletionOracle` also appears in a generic supporting lemma. The main theorem `all_solutions` does **not** assume it: `prefix_oracle_correct` derives the needed completion test from the two named background interfaces and the actual exceptional-quartet reduction.

The finite development uses rooted trees on `X = L \ {anchor}`; `anchor_reduction` supplies the literal quartet/triple correspondence when the anchor is reattached. Label canonicalization removes child-swap duplication. Binary refinements are the reported solution objects; nonbinary compatible trees are not separately enumerated.

Lean's `treeTriples` includes both `(a,b,c)` and `(b,a,c)`. Python normalizes the paired taxa, and the paper's `binom(s,3)` prefix count refers to that normalized encoding. Both encode identical display constraints; Lean's factor of two leaves the `O(n^3)` bound unchanged.

## Executable checks

The truth oracle generates unrooted graph trees by subdividing edges, computes graph distances, and identifies quartets by the four-point rule. It does not call BUILD or the rooted-cluster predicate when establishing the expected quartet output set. Full lists, multiplicities, uniqueness, several anchor choices, and incompatible inputs are checked. The tests also check all 4,096 triple subsets on four rooted taxa, using independently generated five-taxon unrooted graph trees as truth.

# Paper–Lean alignment

All declarations below are in namespace `QuadraticConsensus`. Mathematical definitions match the source set-pair axioms; indexed vertices carry distinct `(S,H)` labels. `Sorted` is the decreasing lexicographic key order that the implementation constructs by stable counting sort.

| Paper statement | Lean declarations | Exact scope |
|---|---|---|
| Lemma 3, strict-taxon chains | `shared_strict_comparable`, `below_shared_is_strict`, `strict_key_less`, `strict_index`, `shared_index_strict` | NC4 gives the chain; equal strict sets are ordered by empty versus nonempty H |
| Lemma 4, pointer identity | `lastSeen_spec`, `parent_iff_next`, `representative_independent` | Literal recursive pointer update; exact nearest strict-set ancestor; any strict taxon gives the same value |
| Lemma 5, covers | `second_head`, `head_interval`, `fibre_interval`, `fibre_below_head_ancestor`, `head_cover_iff`, `nonhead_cover_iff`, `fastHasse_iff_cover` | Both directions of the actual source-cover characterization |
| Lemma 6, minima | `marked_iff_nonminimal`, `unmarked_iff_minimal`, `head_iff_minima_nonempty`, `minima_disjoint`, `minima_at_most_two` | The linear marking rule finds exactly the minima; NC5 bounds their number by two |
| Lemma 7, missing side | `outside_lift`, `outsideNext_iff_next` | First outside-H ancestor equals the head's next strict ancestor |
| Source Algorithm 3 guards | `parent_head_guards`, `sourceArc_iff_literal` | H(parent)=S(child) plus a cover forces H(child)=empty and H(parent) nonempty; extra guards are redundant |
| Theorem 1, new graph identity | `fastArc_iff_sourceArc`, `exact_directed_graph`, `exact_source_algorithm3` | Actual ancestor-to-child adjacency equality on identical labelled vertices, including one-sided-cycle arcs |
| Theorem 2, exact writes | `pointer_writes_bound` | `sum |S_p| ≤ Mn` |
| Theorem 2, quadratic arithmetic | `quadratic_budget` | `Mn+M+n ≤ 7n²` under `n≥1`, `M≤3n` |
| Theorem 2, consensus arithmetic | `consensus_budget_bound` | `tn²+Q(n,M) ≤ 8tn²` under `t,n≥1`, `M≤3n` |

## Credited background and machine boundary

The source Theorems 12/19 prove that their canonical graph is a compressed 1-nested network with exactly the given set-pair encoding; Lemma 17 explains the path climbed by source Algorithm 3; Lemma 21 proves `M≤3n−2`. Their proof of Theorem 22 gives the unchanged encoding and filtering cost. These are cited in the paper and not installed as custom Lean axioms.

The new formal graph theorem uses a fully specified source adjacency relation, not an assumed graph oracle. Formal adjacency equality transfers the already established source graph interpretation in the paper. Root and leaf labels are unchanged by definition.

The conventional phase-by-phase runtime proof counts bitstring scans, stable bucket passes, trie traversals and emitted arcs. The Lean arithmetic records the exact write sum and the finite budgets used by that proof. It does not assert a machine-verified runtime semantics for Python, sorting, tries, or the existing source consensus stages. All 12 Solution targets passed the pinned build and standard axiom audit.

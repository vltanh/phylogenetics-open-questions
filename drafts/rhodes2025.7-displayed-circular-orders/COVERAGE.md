# Paper-to-Lean coverage

All listed Lean proofs are complete **source drafts, uncompiled**. This document separates the exact finite-model targets from the remaining graph interfaces. The paper makes the same distinction in Section 7.

**Question status: Claimed. Formalization status: Partial.** The stronger O(v⁴) total recognition bound uses a shared, query-independent state table; its amortized proof and indexed tree lookup are currently handwritten and implemented.

| Paper statement | Exact source declarations | Boundary |
|---|---|---|
| Lemma 2.1, switching iff disjoint forks | None | Handwritten proof from literal DAG parent choices; independent switching checks. |
| Proposition 2.2, O(v⁴) total oracle for every quartet | None | Handwritten rank invariant, completeness and query-independence proof; one shared memo table with explicit stack. |
| Lemma 3.1, split circularity iff quartet compatibility | None | Handwritten standard tree argument. |
| Lemma 3.2, literal restriction commutes with rotation | `Tree.prune_word` | Actual recursive binary-tree pruning, including suppression of unary survivors. |
| Theorem 3.3, rotation-to-XOR reduction | `Tree.four_shape`, `finite_rotation_table`, `four_rotation`, `rotation_reduction`, `anchored_rotation_reduction` | Valid checks mean actual pruning to four distinct labeled leaves; they do not assume the output equations are correct. |
| Lemma 3.4, complete anchored reflection quotient | `Tree.word_eq_iff`, `Tree.complement_word`, `same_circle_iff`, `normalized_circle_injective`, `normalization_preserves_circle` | Leaf labels are distinct and **every variable occurs in the tree**. The distinguished leaf is external; the dummy root reuses a tag and adds no variable. Coverage and word injectivity are literal. The equivalence of compatible plane embeddings with rotations is handwritten. |
| Theorem 4.1, affine component ambiguity | `affineEquiv`, `count_solutions`, `count_normalized` | Quotient components of actual listed signed edges, including isolated vertices. Requires one satisfying assignment for the counts. |
| Theorem 4.1, obstruction | `signed_walk_value`, `odd_cycle_obstruction` | Inductively defined signed walks; no assumption that the walk is a simple cycle. BFS completeness and complexity are handwritten. |
| Corollary 4.2, agreement with original blob order | None | Uses Rhodes et al. Lemma 5.1, Corollary 5.2 and Theorem 5.3 as cited background. |
| Lemma 5.1, mean four-point identity | `quartet_four_sum`, `mean_four_sum`, `mass_zero_iff`, `maximum_iff_absent` | Defined from literal four-edge pendant lengths and one internal length, then an arbitrary finite positive mixture. |
| Theorem 5.2, population order equality | Above finite mixture and rotation declarations | Applying the finite mixture to actual network switchings and its constant-rate common-inheritance MSC interpretation is handwritten. No continuous coalescent process is implemented. |
| Proposition 5.3, parameter-uniform converse | `bernoulli_survival`, `concentrated_violation`, `explicit_violation` | Exact algebraic bound, including the −3/2 margin. Network length and parameter specialization and continuity are handwritten. |
| Proposition 5.4, deterministic error decoding | `four_sum_error`, `robust_absence_test` | Exact inequalities with the same hypotheses and constants as the paper. |
| Proposition 6.1, literal unbounded-level family | None | Handwritten construction, switching reduction, unique order, and K₃,₃ cofacial obstruction. Finite degree/count/deletion-connectivity/order checks. |
| Theorem 1.2, O(v⁴) full graph recognition/count theorem | Combination of the above | Its finite rotation/count core is in Lean. Shared-state accounting and the O(n²) LCA table are handwritten. The whole theorem is **not** represented as a Lean DAG theorem. |

The manuscript numbers the displayed-tree order-set definition as Definition 1.1; the main theorem is Theorem 1.2. The Palomar metadata targets the 22 exact finite statements, rather than assigning a graph theorem name to an abstract Boolean model.

## Independent Challenge

The independent definition block includes only the recursive tree operations, quartet labels and frames, the signed-edge and walk models, component quotient, solution subtypes, anchored word/equivalence relation, and quartet-distance functions. Required proof terms in the setoid and finite/decidability instances establish well-formed definitions.

It does **not** copy `difference`, `fromComponent`, `affineEquiv`, `addConstant`, `normalize` or `reflectionEquiv`: those proof-producing helpers require library lemmas and are not needed to state the selected targets. Nor does it import or redeclare any target theorem as a background axiom. Every target is a deliberate Challenge hole; every corresponding Solution target delegates to the source proof.

## Work needed for full formal coverage

1. Compile the existing source draft and repair any elaboration or library-version issues.
2. Encode binary DAGs, switchings, directed fork paths and the four-token invariant in Lean.
3. Connect graph suppression to the literal tagged-tree structure and prove the compatible-embedding/rotation correspondence.
4. Formalize the graph algorithm's search completeness, complexity and explicit butterfly family's connectivity and planarity obstruction.
5. Add the network-to-finite-mixture and optional coalescent interpretation as separate formal interfaces.

These are declared remaining formalization tasks, not missing mathematical proofs: the manuscript supplies the corresponding graph and model arguments.

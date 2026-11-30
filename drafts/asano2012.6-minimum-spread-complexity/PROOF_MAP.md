# Paper, definitions, and proof correspondence

The order is a list with each label present exactly once (`ValidOrder`).
`starts`, `joins`, and `hits` scan its actual membership bits. `Arc`, `Walk`,
and `ToLeaf` define literal directed graphs and paths; `descendants` selects
the labels reached by a directed path. No perfect-cluster or isomorphism
oracle is a hypothesis.

| Paper | Canonical Lean declarations | Exact scope |
| --- | --- | --- |
| Lemma 1: accounting | `starts_add_joins`, `hits_eq_filter_length`, `hits_le_card`, `hits_eq_card`, `runs_add_insideEdges`, `runs_le_card` | Counts actual membership words; lists need not be complete for the bound. |
| Lemma 1: universal row | `starts_true`, `runs_univ_le_one`, `runs_univ_eq_one` | Equality requires a nonempty order. A valid order of at least two taxa is nonempty. |
| Lemma 1: linear and adjacency forms | `start_bit_iff`, `adjacency_budget_iff`, `full_order_adjacency_identity`, `full_order_adjacency_budget_iff` | Integer local constraints and exact edge budgets. |
| Lemma 2 | `normalized_feasible_iff`, `normalized_rows_large`, `normalized_rows_cover` | Drops rows of size at most one and adds the universal row; every positive threshold and every order. |
| Proposition 3: acyclicity/depth | `arc_raises_level`, `walk_level`, `walk_length_le_three`, `no_positive_closed_walk` | Every literal walk. |
| Proposition 3: temporal and stack-free | `temporal_arc`, `stack_free` | Explicit time assignment 0,1,1,2 to the four layers. |
| Proposition 3: degrees | `leaf_terminal`, `gate_child_iff`, `row_parent_iff`, `leaf_parent_iff`, `row_two_children`, `gate_two_parents`, `root_two_children`, `root_has_no_parent` | Unique parents/children and distinct degree witnesses. The root's witness is the added universal row. |
| Proposition 3: connectivity/clusters | `root_reaches`, `toLeaf_sound`, `toLeaf_iff`, `descendants_eq` | Actual paths and exact descendant sets. |
| Theorem 4 | `network_feasible_iff`, `normalized_order_equivalence`, `exact_decision_reduction`, `same_feasible_thresholds` | The whole input, every order, every positive threshold; hence equality of integer optima with the baseline one. |

The library has 38 public theorems. The independent Challenge copies only
definitions and all 38 statements. The Solution replays all canonical proofs
with precisely those copied definitions in its own namespace. It does not
import the Challenge, rely on its holes, or apply a theorem about a different
inductive graph type. `sync_submission.py --check` compares the complete source
replay and every target header.

## Explicit boundary

The 1995 fixed-`k` consecutive-ones NP-completeness theorem and the classical
PQ-tree algorithm are external cited results. The Lean targets prove the
concrete mathematical reduction, not a machine-level NP-completeness statement.
The consequences concerning fixed-parameter algorithms and `<3/2`
approximation are conventional complexity deductions in the paper.

The position-assignment integer program uses the formally proved local bit
constraints and accounting identities. Permutation-matrix decoding, the full
MILP data structure, the prefix-search implementation, and operation/bit costs
are explained in prose and checked independently; no full executable
refinement theorem is claimed. Exact finite validation cannot replace Lean
elaboration or the unrestricted proof.

The source-review status must not be shortened to “Lean verified” or
“kernel checked.” Compilation and Comparator replay are intentionally unrun.

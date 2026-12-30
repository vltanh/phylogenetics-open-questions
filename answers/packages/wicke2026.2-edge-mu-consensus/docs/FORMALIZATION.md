# Proof map

[Paper](paper.pdf) · [Declarations and proof dependencies](paper_routes.tsv) · [Comparator targets](../lean/palomar/EdgeMuConsensus/comparator.json)

The independent [Challenge](../lean/palomar/EdgeMuConsensus/Challenge.lean) imports definitions only. The [Solution](../lean/palomar/EdgeMuConsensus/Solution.lean) exposes the same targets under `EdgeMuConsensusDraft` through [Main](../lean/EdgeMuConsensus/Main.lean). The [audit](../lean/scripts/Audit.lean) checks declarations in the library and Solution, allowing `propext`, `Quot.sound` and `Classical.choice`.

| Paper label | Proof | Mathematical statement |
| --- | --- | --- |
| `lem:entry` | [`invariant_entry_sum`](../lean/EdgeMuConsensus/Conditional.lean) | Entry path counts |
| `lem:suffix` | [`suffix_vector_injective`](../lean/EdgeMuConsensus/Conditional.lean) | Injective suffix vectors |
| `lem:increment` | [`integer_multiplicity_increment`](../lean/EdgeMuConsensus/Conditional.lean) | Unit multiplicity change |
| `lem:loss` | [`additive_profile_loss`](../lean/EdgeMuConsensus/Conditional.lean) | Additive profile loss |
| `lem:chain` | [`chain_subset_recurrence`](../lean/EdgeMuConsensus/Conditional.lean) | Minimum chain recurrence |
| `lem:split` | [`complementary_paths_optimal`](../lean/EdgeMuConsensus/Conditional.lean) | Complementary sides |
| `lem:interaction` | [`variable_hybrid_loss_not_separable`](../lean/EdgeMuConsensus/Conditional.lean) | Nested nonseparability |
| `lem:merge` | [`disjoint_merge`](../lean/EdgeMuConsensus/Signature.lean) | Disjoint sums |
| `lem:double` | [`double_exit`](../lean/EdgeMuConsensus/Signature.lean) | Doubling at the hybrid exit |
| `lem:price` | [`tariff_local`](../lean/EdgeMuConsensus/Signature.lean) | Prices on signatures |
| `lem:thin` | [`thin_exact`](../lean/EdgeMuConsensus/Summary.lean) | Exact compression |
| `thm:replace` | [`plan_replacement`](../lean/EdgeMuConsensus/Optimize.lean) | Replacement in a shared context |
| `thm:joint` | [`joint_optimum`](../lean/EdgeMuConsensus/Optimize.lean) | Optimality of the compressed search |
| `lem:size` | [`table_bound`](../lean/EdgeMuConsensus/TableBound.lean) | State bound on a fixed support |
| `lem:charge` | [`multiset_charges`](../lean/EdgeMuConsensus/TableBound.lean) | Multiset charges |
| `lem:tag` | [`tagged_injective`](../lean/EdgeMuConsensus/Paths.lean) | Uniqueness of tagged counts |

## Hypotheses and interpretation

[Model](../lean/EdgeMuConsensus/Model.lean) uses finite keys for the union of the input and candidate features, and arbitrary nonempty disjoint supports for ordinary exits. The entry identity counts the hybrid exit twice. The chain recurrence and complementary split assume a function giving attained optimal chain costs on every subset. The paper supplies those values by finite minimization. The interaction target is the failure of additivity of the stated matrix.

[PathGraph](../lean/EdgeMuConsensus/PathDefs.lean) assumes decreasing natural rank, terminal coordinates private among terminals, summation over children and a nonunary child with a unique parent at every internal vertex. Equal counts imply equal vertices within each unary status. In the paper's candidates, unary vertices are exactly reticulations.

[SearchDefs](../lean/EdgeMuConsensus/SearchDefs.lean) uses a finite set of observed vectors. The tariff sets input counts to zero outside that set. A plan is a finite expression of choices, joins and shared hybrid subtrees. The replacement theorem compares two evaluations in equivalent contexts, preserving membership and providing a representative of no greater cost. The joint optimum theorem assumes a nonempty full table at zero context and optimizes internal cost plus the root price. The baseline in the multiset identity is independent of this choice. The size bound applies to a single fixed nonempty support.

The graph interpretation of the fixed scaffold, routing features to their owning blob, computing the nested example from its graph, decomposition into the exhaustive plan, decoding and running time are manuscript arguments. Lean works with disjoint exit supports, ranked graphs carrying recursive path counts and finite plans with rational weights.

The [executable checks](../VERIFICATION.md) use independent enumeration. They do not establish a formal refinement of the Python implementation.

# Paper–Lean correspondence and verification boundary

The pinned Lean build and axiom audit passed. Lean and NanoDa accepted all
11 public targets in Comparator replay. The paper uses the finite species-cell
definitions in `Defs.lean`.
Child indices distinguish the input subtrees, not extra orderings of an
unlabeled tree. No new axiom or admitted proof occurs in the proof library.

| Paper statement | Declaration | Scope |
| --- | --- | --- |
| Proposition 2, local/global ancestry | `Tree.global_iff_local`, `compatible_trans` | All strict gene-ancestor pairs are recovered from local edges. |
| Proposition 2, forced daughter | `Tree.daughter_witness_unique`, `Tree.child_image_in_daughter` | Actual prefix paths and nonempty observed gene subtrees. |
| Proposition 2, arity/binary duplication | `Tree.speciation_arity_le`, `Tree.nonbinary_not_duplication` | Arbitrary species degree; duplication has exactly two children. |
| Proposition 3, missing branches | `missing_daughters`, `passage_daughters`, `speciation_losses`, `route_losses` | Exact finite-set cardinalities and their recursive sum. Global tagging of an explicit completed tree is described in the text. |
| Proposition 3, route structure | `next_daughter_exists`, `edgeLoss_first_daughter` | Prefix-closed actual species tree and concrete route cost. |
| Theorem 4, canonical product | `Tree.child_decomposition` | Bijection of actual vertex assignments with indexed child assignments. |
| Theorem 4, exact weighted count | `Tree.dp_eq_specification` | General commutative semiring; independent all-map specification. |
| Theorem 4, joint coefficients | `Tree.joint_coefficient`, `Tree.monomial_weight` | Actual binary duplication and hard loss costs; every pair `(d,l)`. |
| Theorem 5, concrete rank bridge | `Tree.allowed_rank_injective`, `Tree.compatible_iff_rank_of_allowed`, `Tree.hard_local_iff_rank_local` | No relaxed inequality oracle; cell paths and observed labels supply the bridge. |
| Theorem 5, closure | `Tree.hard_min_max_closed` | Actual global hard maps. Finite distributive-lattice terminology follows from the coordinate embedding and pointwise chain laws. |
| Corollary 6, median consensus | `median_feasible`, `scalar_median_optimal`, `median_consensus` | Finite allowed-rank encoding; `L1` cell-rank distance only. |

## Explicitly outside Lean

The paper includes a text proof of the optimized species-aggregate traversal
and its `O(|G||S|)` **semiring-operation** count. Lean proves the
underlying generic recurrence and local first-daughter loss identity, not the
whole optimized traversal or its operation-cost semantics. The Python
program, its generators and probabilistic sampling implementation are not
extracted from Lean. Exact integer-weighted sampling is justified by the
canonical product argument in the text. Timings, bit complexity and
constant-delay edit outputs are not claimed.

No binary-resolution or soft-polytomy equivalence is assumed. No theorem
claims the exact event model of Vernot's conditional-duplication/PCC losses,
or full DLCoal genealogy semantics.

module

public import SmallerCuts.Defs

@[expose] public section

set_option autoImplicit false

namespace SmallerCuts

open scoped BigOperators

theorem smaller_le_half (cut : Cut) {N : ℕ} (hsize : cut.left + cut.right ≤ N) :
    cut.smaller ≤ N / 2 := by
  sorry

theorem total_smaller_le (cuts : List Cut) {N m : ℕ} (hcount : cuts.length ≤ m)
    (hsize : ∀ cut ∈ cuts, cut.left + cut.right ≤ N) : totalSmaller cuts ≤ m * (N / 2) := by
  sorry

theorem nonbridge_rank_drop (vertices remainingEdges components : ℕ)
    (hvalid : vertices ≤ remainingEdges + components) :
    (GraphCounts.mk vertices (remainingEdges + 1) components).cycleRank =
      (GraphCounts.mk vertices remainingEdges components).cycleRank + 1 := by
  sorry

theorem bridge_rank_invariant (vertices remainingEdges components : ℕ) :
    (GraphCounts.mk vertices (remainingEdges + 1) components).cycleRank =
      (GraphCounts.mk vertices remainingEdges (components + 1)).cycleRank := by
  sorry

theorem isolated_vertex_rank_invariant (remainingVertices edges remainingComponents : ℕ) :
    (GraphCounts.mk (remainingVertices + 1) edges (remainingComponents + 1)).cycleRank =
      (GraphCounts.mk remainingVertices edges remainingComponents).cycleRank := by
  sorry

theorem replacement_charges_le_rank {initial final : ℕ} {steps : List Bool}
    (history : RankTrace initial steps final) : final + charges steps ≤ initial := by
  sorry

theorem halving_trace_product {initial final : ℕ} {steps : List Bool}
    (history : ShrinkTrace initial steps final) : 2 ^ charges steps * final ≤ initial := by
  sorry

theorem halving_trace_log_bound {initial final : ℕ} {steps : List Bool}
    (history : ShrinkTrace initial steps final) (hfinal : 1 ≤ final) :
    charges steps ≤ Nat.log 2 initial := by
  sorry

theorem sum_bridge_charges {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
    (smallSide : I → Finset V) {limit : ℕ}
    (hvertex : ∀ v, (∑ i, if v ∈ smallSide i then 1 else 0) ≤ limit) : (∑ i, (smallSide i).card) ≤ Fintype.card V * limit := by
  sorry

theorem rank_sensitive_bound (temporary : List Cut) {permanent N rank : ℕ}
    (hbridge : permanent ≤ N * Nat.log 2 N) (hcount : temporary.length ≤ rank)
    (hsize : ∀ cut ∈ temporary, cut.left + cut.right ≤ N) :
    permanent + totalSmaller temporary ≤ N * Nat.log 2 N + rank * (N / 2) := by
  sorry

theorem total_selected_lower (cuts : List Cut) {k lower : ℕ} (hcount : k ≤ cuts.length)
    (hsize : ∀ cut ∈ cuts, lower ≤ cut.left ∧ lower ≤ cut.right) : k * lower ≤ totalSmaller cuts := by
  sorry

end SmallerCuts

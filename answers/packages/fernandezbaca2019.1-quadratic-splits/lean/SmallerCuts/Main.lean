module

public import SmallerCuts.Defs

@[expose] public section

set_option autoImplicit false

namespace SmallerCuts

open scoped BigOperators

theorem smaller_le_half (cut : Cut) {N : ℕ} (hsize : cut.left + cut.right ≤ N) :
    cut.smaller ≤ N / 2 := by
  have hleft : cut.smaller ≤ cut.left := min_le_left _ _
  have hright : cut.smaller ≤ cut.right := min_le_right _ _
  omega

theorem total_smaller_le (cuts : List Cut) {N m : ℕ} (hcount : cuts.length ≤ m)
    (hsize : ∀ cut ∈ cuts, cut.left + cut.right ≤ N) : totalSmaller cuts ≤ m * (N / 2) := by
  have hsum : totalSmaller cuts ≤ cuts.length * (N / 2) := by
    clear hcount m
    induction cuts with
    | nil => simp [totalSmaller]
    | cons cut cuts ih =>
      have hhead := smaller_le_half cut (hsize cut (by simp))
      have htail := ih (fun rest hrest => hsize rest (by simp [hrest]))
      simpa [totalSmaller, Nat.succ_mul, Nat.add_comm] using Nat.add_le_add hhead htail
  exact hsum.trans (Nat.mul_le_mul_right _ hcount)

theorem nonbridge_rank_drop (vertices remainingEdges components : ℕ)
    (hvalid : vertices ≤ remainingEdges + components) :
    (GraphCounts.mk vertices (remainingEdges + 1) components).cycleRank =
      (GraphCounts.mk vertices remainingEdges components).cycleRank + 1 := by
  simp only [GraphCounts.cycleRank]
  omega

theorem bridge_rank_invariant (vertices remainingEdges components : ℕ) :
    (GraphCounts.mk vertices (remainingEdges + 1) components).cycleRank =
      (GraphCounts.mk vertices remainingEdges (components + 1)).cycleRank := by
  simp only [GraphCounts.cycleRank]
  omega

theorem isolated_vertex_rank_invariant (remainingVertices edges remainingComponents : ℕ) :
    (GraphCounts.mk (remainingVertices + 1) edges (remainingComponents + 1)).cycleRank =
      (GraphCounts.mk remainingVertices edges remainingComponents).cycleRank := by
  simp only [GraphCounts.cycleRank]
  omega

theorem replacement_charges_le_rank {initial final : ℕ} {steps : List Bool}
    (history : RankTrace initial steps final) : final + charges steps ≤ initial := by
  induction history with
  | nil => simp [charges]
  | cons hdrop _ ih =>
    simp only [charges, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem halving_trace_product {initial final : ℕ} {steps : List Bool}
    (history : ShrinkTrace initial steps final) : 2 ^ charges steps * final ≤ initial := by
  induction history with
  | nil => simp [charges]
  | @cons start mid finish marked rest hshrink _ ih =>
    cases marked with
    | false => simpa [charges, charge] using ih.trans hshrink
    | true =>
      have hmul := Nat.mul_le_mul_left 2 ih
      have hscaled := hmul.trans hshrink
      simpa [charges, charge, Nat.add_comm 1, pow_succ, Nat.mul_assoc, Nat.mul_left_comm,
        Nat.mul_comm] using hscaled

theorem halving_trace_log_bound {initial final : ℕ} {steps : List Bool}
    (history : ShrinkTrace initial steps final) (hfinal : 1 ≤ final) :
    charges steps ≤ Nat.log 2 initial := by
  apply Nat.le_log_of_pow_le (by decide)
  have hmul := Nat.mul_le_mul_left (2 ^ charges steps) hfinal
  exact (by simpa using hmul : 2 ^ charges steps ≤ 2 ^ charges steps * final).trans
    (halving_trace_product history)

theorem sum_bridge_charges {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
    (smallSide : I → Finset V) {limit : ℕ}
    (hvertex : ∀ v, (∑ i, if v ∈ smallSide i then 1 else 0) ≤ limit) : (∑ i, (smallSide i).card) ≤ Fintype.card V * limit := by
  calc
    (∑ i, (smallSide i).card) = ∑ i, ∑ v, if v ∈ smallSide i then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      simp
    _ = ∑ v, ∑ i, if v ∈ smallSide i then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ _v : V, limit := Finset.sum_le_sum fun v _ => hvertex v
    _ = Fintype.card V * limit := by simp

theorem rank_sensitive_bound (temporary : List Cut) {permanent N rank : ℕ}
    (hbridge : permanent ≤ N * Nat.log 2 N) (hcount : temporary.length ≤ rank)
    (hsize : ∀ cut ∈ temporary, cut.left + cut.right ≤ N) :
    permanent + totalSmaller temporary ≤ N * Nat.log 2 N + rank * (N / 2) := by
  exact Nat.add_le_add hbridge (total_smaller_le temporary hcount hsize)

theorem total_selected_lower (cuts : List Cut) {k lower : ℕ} (hcount : k ≤ cuts.length)
    (hsize : ∀ cut ∈ cuts, lower ≤ cut.left ∧ lower ≤ cut.right) : k * lower ≤ totalSmaller cuts := by
  have hsum : cuts.length * lower ≤ totalSmaller cuts := by
    clear hcount k
    induction cuts with
    | nil => simp [totalSmaller]
    | cons cut cuts ih =>
      obtain ⟨hleft, hright⟩ := hsize cut (by simp)
      have hhead : lower ≤ cut.smaller := le_min hleft hright
      have htail := ih (fun rest hrest => hsize rest (by simp [hrest]))
      simpa [totalSmaller, Nat.succ_mul, Nat.add_comm] using Nat.add_le_add hhead htail
  exact (Nat.mul_le_mul_right _ hcount).trans hsum

end SmallerCuts

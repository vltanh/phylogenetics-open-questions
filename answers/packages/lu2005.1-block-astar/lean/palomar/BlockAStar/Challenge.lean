module

public import BlockAStar.Defs

public section

namespace BlockAStar

open scoped BigOperators

variable {k : ℕ} {α : Type}

theorem corridor_iff [DecidableEq α] (m : Model k α) (phase : ℕ) (hphase : phase ≤ m.bands.length)
    (lo hi p : Position k) (hlo : LowerEnds m phase lo) (hhi : UpperStarts m phase hi) :
    InCorridor m phase p ↔ ∀ i, lo i ≤ p i ∧ p i ≤ hi i := by
  sorry

theorem last_residue_mode (cols : List (Column k α)) (i h : Fin k) :
    mode (lastResidue cols i) (lastResidue cols h) = lastPairMode cols i h := by
  sorry

theorem ordinal_shape_mode (raw : Shape k) (i h : Fin k) :
    mode (ordinalShape raw i) (ordinalShape raw h) = mode (raw i) (raw h) := by
  sorry

theorem next_shape_pair_mode (shape : Shape k) (advance : Finset (Fin k)) (i h : Fin k) :
    mode (nextShape shape advance i) (nextShape shape advance h) =
      if i ∈ advance then
        if h ∈ advance then .equal else .left
      else if h ∈ advance then .right else mode (shape i) (shape h) := by
  sorry

theorem canonical_pair_mode (s : State k) (i h : Fin k) :
    mode ((pairState s i h).shape 0) ((pairState s i h).shape 1) =
      mode (s.shape i) (s.shape h) := by
  sorry

theorem pair_score_append (m : Model k α) (i h : Fin k) (incoming : Mode)
    (left right : List (Column k α)) :
    pairScore m i h incoming (left ++ right) =
      pairScore m i h incoming left +
        pairScore m i h (left.foldl (fun md c => updateMode md (c i) (c h)) incoming) right := by
  sorry

theorem gapless_band_resets (cols : List (Column k α)) (i h : Fin k) (incoming : Mode)
    (nonempty : cols ≠ []) (gapless : ∀ c ∈ cols, (c i).isSome ∧ (c h).isSome) :
    cols.foldl (fun md c => updateMode md (c i) (c h)) incoming = .equal := by
  sorry

theorem layer_capacity (width : Position k) :
    let r := ∑ i, width i
    let active := (Finset.univ.filter fun i => 0 < width i).card
    (∏ i, (width i + 1)) * (active + 1) ^ active ≤ 2 ^ r * (r + 1) ^ r := by
  sorry

theorem pair_bound_consistent
    (pairCost source target : Fin k → Fin k → ℚ)
    (bellman : ∀ i h, i < h → source i h ≤ pairCost i h + target i h) :
    (∑ i, ∑ h, if i < h then source i h else 0) ≤
      (∑ i, ∑ h, if i < h then pairCost i h else 0) +
      (∑ i, ∑ h, if i < h then target i h else 0) := by
  sorry

theorem pair_bound_admissible (cost potential : ℕ → ℚ) (length : ℕ)
    (consistent : ∀ i < length, potential i ≤ cost i + potential (i + 1))
    (terminal : potential length = 0) :
    potential 0 ≤ ∑ i ∈ Finset.range length, cost i := by
  sorry

theorem pair_bound_dominates
    (free constrained : Fin k → Fin k → Set ℚ)
    (freeCost constrainedCost : Fin k → Fin k → ℚ)
    (freeLeast : ∀ i h, i < h → IsLeast (free i h) (freeCost i h))
    (constrainedLeast : ∀ i h, i < h → IsLeast (constrained i h) (constrainedCost i h))
    (subset : ∀ i h, i < h → constrained i h ⊆ free i h) :
    (∑ i, ∑ h, if i < h then freeCost i h else 0) ≤
    ∑ i, ∑ h, if i < h then constrainedCost i h else 0 := by
  sorry

theorem reduced_edge_nonnegative {cost source target : ℚ}
    (consistent : source ≤ cost + target) :
    0 ≤ cost + target - source := by
  sorry

end BlockAStar

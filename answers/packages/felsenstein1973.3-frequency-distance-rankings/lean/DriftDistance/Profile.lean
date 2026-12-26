module
public import DriftDistance.Natural
@[expose] public noncomputable section
namespace DriftDistance
open Finset

theorem common_scale (a b c D : ℚ) (pos : 0<D) :
    max (a/D^5) (max (b/D^7) (c/D^8)) = max (a*D^3) (max (b*D) c)/D^8 := by
  rw [←max_div_div_right (by positivity),←max_div_div_right (by positivity)]
  congr 1
  · field_simp
  congr 1
  · field_simp

theorem prof_scaled (v : Obs (Count 14)) (i : I) :
    profiled v i = (profNum v i:ℚ) / unitD 14 ^ 8 := by
  let g (r : Count 14) := max (numPr r 2 1 v i * unitD 14 ^ 3)
    (max (numPr r 3 1 v i * unitD 14) (numPr r 3 2 v i))
  let f (r : Count 14) := max (Pr r 2 1 v i) (max (Pr r 3 1 v i) (Pr r 3 2 v i))
  have pos : 0 < (unitD 14:ℚ) := by unfold unitD;positivity
  have h (r) : f r = (g r:ℚ)/unitD 14 ^ 8 := by
    unfold f g
    rw [rationalPr r 2 1 v i (by decide),rationalPr r 3 1 v i (by decide),
      rationalPr r 3 2 v i (by decide)]
    push_cast
    exact common_scale _ _ _ _ pos
  obtain ⟨r,hr,he⟩ := exists_mem_eq_sup univ univ_nonempty g
  change univ.sup' univ_nonempty f = ((univ.sup g:ℕ):ℚ)/unitD 14 ^ 8
  apply le_antisymm
  · rw [sup'_le_iff]
    intro s hs
    rw [h]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_sup hs)) (by positivity)
  rw [he,←h]
  exact le_sup' f hr

theorem profile_best (v : Obs (Count 14)) :
    best (profiled v) = nbest (profNum v) :=
  bestNat _ _ _ (by unfold unitD;positivity) (prof_scaled v)
end DriftDistance

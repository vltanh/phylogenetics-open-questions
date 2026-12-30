module
public import DriftDistance.Policy
public import DriftDistance.Profile
@[expose] public noncomputable section
namespace DriftDistance
open Finset

def ages (r : Count 4) (v : Trial) (i : I) : ℚ :=
  max (Pr r 2 1 v i) (max (Pr r 3 1 v i) (Pr r 3 2 v i))
def unknownRoot (v : Trial) (i : I) : ℚ :=
  univ.sup' univ_nonempty fun r => ages r v i

def agesN (r : Count 4) (v : Trial) (i : I) : ℕ :=
  max (numPr r 2 1 v i * unitD 4 ^ 3)
    (max (numPr r 3 1 v i * unitD 4) (numPr r 3 2 v i))
def unknownN (v : Trial) (i : I) : ℕ := univ.sup fun r => agesN r v i

theorem ages_scaled (r : Count 4) (v : Trial) (i : I) :
    ages r v i = (agesN r v i:ℚ) / unitD 4 ^ 8 := by
  unfold ages agesN
  rw [rationalPr r 2 1 v i (by decide),rationalPr r 3 1 v i (by decide),
    rationalPr r 3 2 v i (by decide)]
  push_cast
  exact common_scale _ _ _ _ (by unfold unitD;positivity)

theorem unknown_scaled (v : Trial) (i : I) :
    unknownRoot v i = (unknownN v i:ℚ) / unitD 4 ^ 8 := by
  let g (r : Count 4) := agesN r v i
  let f (r : Count 4) := ages r v i
  have pos : 0 < (unitD 4:ℚ) := by unfold unitD;positivity
  have h (r) : f r = (g r:ℚ)/unitD 4 ^ 8 := ages_scaled r v i
  obtain ⟨r,hr,he⟩ := exists_mem_eq_sup univ univ_nonempty g
  change univ.sup' univ_nonempty f = ((univ.sup g:ℕ):ℚ)/unitD 4 ^ 8
  apply le_antisymm
  · rw [sup'_le_iff]
    intro s hs
    rw [h]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_sup hs)) (by positivity)
  rw [he,←h]
  exact le_sup' f hr

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 32768 in
theorem nuisance_check :
    ∀ x y z, let v : Trial := ⟨x,y,z⟩
             nbest (agesN 2 v) = nbest (numPr 2 2 1 v) ∧
             nbest (unknownN v) = nbest (numPr 2 3 1 v) := by
  decide +kernel

theorem nuisance_sets (v : Trial) :
    best (ages 2 v) = best (Pr 2 2 1 v) ∧ best (unknownRoot v) = best (Pr 2 3 1 v) := by
  have pos : 0 < (unitD 4:ℚ) := by unfold unitD;positivity
  rw [bestNat _ _ _ (by positivity) (ages_scaled 2 v),
    bestNat _ _ _ (by positivity) (unknown_scaled v),
    bestNat _ _ _ (by positivity) (fun i => rationalPr 2 2 1 v i (by decide)),
    bestNat _ _ _ (by positivity) (fun i => rationalPr 2 3 1 v i (by decide))]
  exact nuisance_check v.x v.y v.z
end DriftDistance

module

public import ShimodairaWeights.Normal

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology BigOperators

namespace ShimodairaWeights

theorem all_tie_controls_coverage {d : ℕ} (law : Measure (Scores d))
    [IsProbabilityMeasure law] (p : ℝ) (delta t : Scores d)
    (null : ∀ i, delta i ≤ 0) (calibration : p ≤ retain law (fun _ => 0) t) :
    p ≤ retain law delta t := by
  refine calibration.trans (measureReal_mono fun z hz i => ?_)
  have hi := hz i
  change z i + 0 ≤ t i at hi
  linarith [null i]

theorem independent_single_challenger {d : ℕ} (h t : Scores d) (i : Fin d) :
    retain (standardProduct d) (fun j => if j = i then h i else 0) t =
      oneChallenger h t i := by
  let u : Scores d := fun j => t j - (if j = i then h i else 0)
  have hEvent : {z : Scores d | ∀ j, z j + (if j = i then h i else 0) ≤ t j} =
      univ.pi (fun j => Iic (u j)) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Iic]
    change (∀ j, z j + (if j = i then h i else 0) ≤ t j) ↔
      ∀ j, z j ≤ u j
    exact forall_congr' fun j => le_sub_iff_add_le.symm
  unfold retain
  rw [hEvent, standardProduct, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  change (∏ j, normalCDF (u j)) =
    (∏ j, normalCDF (t j)) * (normalCDF (t i - h i) / normalCDF (t i))
  classical
  have hProd (scores : Scores d) :=
    Finset.mul_prod_erase (s := Finset.univ) (fun j => normalCDF (scores j)) (Finset.mem_univ i)
  rw [← hProd u, ← hProd t]
  have hErase : (∏ j ∈ (Finset.univ : Finset (Fin d)).erase i, normalCDF (u j)) =
      ∏ j ∈ (Finset.univ : Finset (Fin d)).erase i, normalCDF (t j) := by
    exact Finset.prod_congr rfl fun j hj => by simp [u, (Finset.mem_erase.mp hj).1]
  rw [hErase, show u i = t i - h i by simp [u]]
  field_simp [(normalCDF_positive (t i)).ne']

end ShimodairaWeights

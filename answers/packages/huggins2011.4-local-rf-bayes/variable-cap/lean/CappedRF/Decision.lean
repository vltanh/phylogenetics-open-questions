module

public import CappedRF.Paired
public import CappedRF.Rounding

@[expose] public noncomputable section

namespace CappedRF

open scoped Classical BigOperators

private def pairedAssignments {m d : ℕ} (A : Fin m → Assignment d) : Fin (m+m) → Assignment d :=
  Fin.addCases A (fun i j => !(A i j))

private theorem cast_pairLoss {m d : ℕ} (A : Fin m → Assignment d) (T : Family d) :
    (pairLoss A T : ℝ) =
      weightedLoss (fun i => cube (pairedAssignments A i)) (fun _ => 1) d T := by
  simp only [weightedLoss, Fin.sum_univ_add, pairedAssignments, Fin.addCases_left, Fin.addCases_right,
    one_mul, pairLoss, Int.cast_sum, Int.cast_add, Int.cast_min, Int.cast_natCast,
    Finset.sum_add_distrib]

theorem decisionEquivalence {m d : ℕ} (hd : 0 < d) (A : Fin m → Assignment d) (h : ℤ)
    (binaryOnly : Bool) :
    (∃ T : Family d, (if binaryOnly then Binary T else Hierarchy T) ∧
      pairLoss A T ≤ 2 * (m : ℤ) * d - h) ↔
    ∃ (u : Assignment m) (x : Assignment d), h ≤ bilinear A u x := by
  constructor
  · rintro ⟨T, ht, hr⟩
    have hT : Hierarchy T := by
      cases binaryOnly
      · exact ht
      · exact ht.1
    obtain ⟨x, hx⟩ := roundDecision (pairedAssignments A) (fun _ => 1) (by simp) d T hT
    have hpair : pairLoss A (cube x) ≤ pairLoss A T := by
      have hc : (pairLoss A (cube x) : ℝ) ≤ (pairLoss A T : ℝ) := by
        rwa [cast_pairLoss, cast_pairLoss]
      exact_mod_cast hc
    exact (cubeThreshold A h).mp ⟨x, hpair.trans hr⟩
  · intro hbil
    obtain ⟨x, hscore⟩ := (cubeThreshold A h).mpr hbil
    have hb := cornerBinary hd x
    refine ⟨cube x, ?_, hscore⟩
    cases binaryOnly
    · exact hb.1
    · exact hb

end CappedRF

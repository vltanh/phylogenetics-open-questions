module

public import ReversibleGamma.Defs
public import ReversibleGamma.Gamma

@[expose] public noncomputable section

namespace ReversibleGamma

/-- Distinct rate laws have identical pattern probabilities on equilateral tripods.  Paper `ext:threshold`. -/
theorem tripod_collision {Ω : Type*} [DecidableEq Ω] (π : Ω → ℝ) :
    tripodCell π ⟨31/76, 1, by norm_num, by norm_num, by norm_num⟩ (19/7) =
    tripodCell π ⟨7/16, 2, by norm_num, by norm_num, by norm_num⟩ 1 := by
  funext i j k
  obtain ⟨a,b⟩ := sharp_tripod
  simp only [tripodMoments, Prod.mk.injEq] at a b
  simp only [tripodCell, a.1, a.2, b.1, b.2]

/-- The resolved symmetric binary quartet fails to identify the invariant fraction.  Paper `ext:threshold`. -/
theorem binary_collision :
    signs ⟨3/11, 1, by norm_num, by norm_num, by norm_num⟩ (11/5) =
    signs ⟨1/3, 2, by norm_num, by norm_num, by norm_num⟩ 1 := by
  funext i j k l
  norm_num [signs, survival, Real.rpow_neg_one, Real.rpow_neg, Real.rpow_two]

end ReversibleGamma

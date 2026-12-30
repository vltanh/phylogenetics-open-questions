module

public import SweepTracts.Evolution
public import SweepTracts.PedigreeDefs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

/-- `prop:small` Agreement profiles for the focal laws. -/
theorem small_excess (t : ℝ) :
    normalizedGain (11/12) (mean slowLaw (smallProfile t)) = slowExcess t ∧
    normalizedGain (11/12) (mean smallNeutral (smallProfile t)) = smallExcess t ∧
    normalizedGain (11/12) (mean fastLaw (smallProfile t)) = fastExcess t := by
  norm_num [normalizedGain,mean,SmallState,Fintype.sum_prod_type,Fin.sum_univ_four,
    Fin.sum_univ_three,slowLaw,fastLaw,smallNeutral,conditioned,smallLaw,rootWeight,
    score,smallGood,smallProfile,smallRoot,smallSurvival,slowExcess,smallExcess,fastExcess]
  exact ⟨by ring,by ring,by ring⟩

theorem reversal_values :
    slowExcess (1/2) = -11/64 ∧ smallExcess (1/2) = 19491/180224 ∧
    smallExcess (1/4) = 2002387/92274688 ∧ fastExcess (1/4) = 1/16 := by
  norm_num [slowExcess,smallExcess,fastExcess]

private theorem root_exists (f : ℝ → ℝ) (hf : Continuous f)
    (h₀ : f 0 = 0) (h₁ : f 1 = 1) :
    ∃ x ∈ Set.Ioo (0:ℝ) 1, f x = 1/20 := by
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) hf.continuousOn
    (show (1:ℝ)/20 ∈ Set.Icc (f 0) (f 1) by rw [h₀,h₁]; constructor <;> norm_num)
  refine ⟨x,⟨lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_⟩,he⟩
  · rintro rfl
    linarith
  · rintro rfl
    linarith

private theorem small_monotone (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    smallExcess x ≤ smallExcess y := by
  have hy := hx.trans hxy
  unfold smallExcess
  gcongr

/-- `prop:small` Opposite threshold effects at the five percent level. -/
theorem threshold_reversal :
    (∃ x ∈ Set.Ioo (0:ℝ) 1, slowExcess x = 1/20) ∧
    (∃ y ∈ Set.Ioo (0:ℝ) 1, smallExcess y = 1/20) ∧
    (∃ z ∈ Set.Ioo (0:ℝ) 1, fastExcess z = 1/20) ∧
    ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z →
      slowExcess x = 1/20 → smallExcess y = 1/20 → fastExcess z = 1/20 →
      -Real.log x < Real.log 2 ∧ Real.log 2 < -Real.log y ∧
        -Real.log y < Real.log 4 ∧ Real.log 4 < -Real.log z := by
  refine ⟨root_exists slowExcess (by unfold slowExcess; fun_prop)
      (by norm_num [slowExcess]) (by norm_num [slowExcess]),
    root_exists smallExcess (by unfold smallExcess; fun_prop)
      (by norm_num [smallExcess]) (by norm_num [smallExcess]),
    root_exists fastExcess (by unfold fastExcess; fun_prop)
      (by norm_num [fastExcess]) (by norm_num [fastExcess]),?_⟩
  intro x y z hx hy hz h₁ h₂ h₃
  obtain ⟨_,h₄,h₅,_⟩ := reversal_values
  have h₆ : 1/2 < x := by
    by_contra! h
    have h₇ : x^2 ≤ 1/4 := by nlinarith
    unfold slowExcess at h₁
    have h₈ : 0 ≤ 1-x^2-x^4 := by nlinarith [sq_nonneg x]
    nlinarith only [mul_nonneg (sq_nonneg x) h₈,h₁]
  have h₇ : y < 1/2 := by
    by_contra! h
    linarith only [h₄,h₂,small_monotone _ _ (by norm_num) h]
  have h₈ : 1/4 < y := by
    by_contra! h
    linarith only [h₅,h₂,small_monotone _ _ hy.le h]
  have h₉ : z < 1/4 := by unfold fastExcess at h₃; nlinarith
  have hx' := Real.log_lt_log (by norm_num) h₆
  have hy' := Real.log_lt_log hy h₇
  have hy'' := Real.log_lt_log (by norm_num) h₈
  have hz' := Real.log_lt_log hz h₉
  simp only [one_div,Real.log_inv] at hx' hy' hy'' hz'
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end SweepTracts

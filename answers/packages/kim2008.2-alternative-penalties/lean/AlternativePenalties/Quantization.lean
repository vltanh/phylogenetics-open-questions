import AlternativePenalties.Defs

open MeasureTheory
open scoped BigOperators

namespace AlternativePenalties

private theorem atom_bound {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (prob : atomLaw p) (x : Ω) : p x ≤ 1 := by
  classical
  rw [← prob.2]
  exact Finset.single_le_sum (fun y _ => prob.1 y) (Finset.mem_univ x)

private theorem totalVariation_le_one {Ω : Type} [Fintype Ω] (p q : Ω → ℝ)
    (hp : atomLaw p) (hq : atomLaw q) : totalVariation p q ≤ 1 := by
  have bound : ∑ x, |p x - q x| ≤ ∑ x, (p x + q x) := Finset.sum_le_sum fun x _ =>
    abs_le.mpr ⟨by linarith [hp.1 x], by linarith [hq.1 x]⟩
  rw [Finset.sum_add_distrib, hp.2, hq.2] at bound
  unfold totalVariation
  linarith

/-- Averaging component laws under coupled bounded-bin quantization incurs the kernel error and tail mass. -/
theorem quantized_rate_law_bound {Ω : Type} [Fintype Ω]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (p : ℝ → Ω → ℝ)
    (quant : ℝ → ℝ) (hquant : Measurable quant)
    (hm : ∀ x, Measurable (fun r => p r x)) (hp : ∀ r, atomLaw (p r))
    (R h C : ℝ) (hh : 0 ≤ h) (hC : 0 ≤ C)
    (hbin : ∀ r, r ≤ R → |quant r - r| ≤ h)
    (hker : ∀ r s, totalVariation (p r) (p s) ≤ C * |r - s|) :
    totalVariation (rateMixture ν p) (rateMixture ν (p ∘ quant)) ≤
      C * h + (ν (Set.Ioi R)).toReal := by
  let q := p ∘ quant
  have ip (x : Ω) : Integrable (fun r => p r x) ν :=
    Integrable.of_mem_Icc 0 1 (hm x).aemeasurable (Filter.Eventually.of_forall fun r => ⟨(hp r).1 x, atom_bound _ (hp r) x⟩)
  have iq (x : Ω) : Integrable (fun r => q r x) ν :=
    Integrable.of_mem_Icc 0 1 ((hm x).comp hquant).aemeasurable
      (Filter.Eventually.of_forall fun r => ⟨(hp (quant r)).1 x, atom_bound _ (hp (quant r)) x⟩)
  let d := fun x r => |p r x - q r x|
  have id (x : Ω) : Integrable (d x) ν := (ip x).sub (iq x) |>.abs
  have first : totalVariation (rateMixture ν p) (rateMixture ν q) ≤
      ∫ r, totalVariation (p r) (q r) ∂ν := by
    unfold totalVariation rateMixture
    rw [integral_div, integral_finsetSum]
    · apply div_le_div_of_nonneg_right _ (by norm_num)
      apply Finset.sum_le_sum
      intro x _
      rw [← integral_sub (ip x) (iq x)]
      exact abs_integral_le_integral_abs
    · intro x _
      exact id x
  let tail : ℝ → ℝ := (Set.Ioi R).indicator (fun _ => 1)
  have iTail : Integrable tail ν := (integrable_const _).indicator measurableSet_Ioi
  have iBound : Integrable (fun r => C * h + tail r) ν := (integrable_const _).add iTail
  have iTV : Integrable (fun r => totalVariation (p r) (q r)) ν := by
    unfold totalVariation
    exact (integrable_finsetSum _ fun x _ => id x).div_const _
  have point (r : ℝ) : totalVariation (p r) (q r) ≤ C * h + tail r := by
    by_cases large : R < r
    · rw [show tail r = 1 by simp [tail, large]]
      have := totalVariation_le_one (p r) (q r) (hp r) (hp (quant r))
      linarith [mul_nonneg hC hh]
    · rw [show tail r = 0 by simp [tail, large], add_zero]
      have distance : |r - quant r| ≤ h := by rw [abs_sub_comm]; exact hbin r (le_of_not_gt large)
      exact (hker r (quant r)).trans (mul_le_mul_of_nonneg_left distance hC)
  refine first.trans ((integral_mono iTV iBound point).trans_eq ?_)
  rw [integral_add (integrable_const _) iTail]
  unfold tail
  rw [integral_indicator measurableSet_Ioi]
  simp [Measure.real]

end AlternativePenalties

module

public import DistanceMoments.Measurement

set_option autoImplicit false

@[expose] public section

namespace DistanceMoments
noncomputable section
open Finset

variable {X H Ω : Type} [Fintype H] [MeasurableSpace Ω]
open MeasureTheory
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ε : Ω → Metric X} {Q : Quartet X} {p : H → ℝ} {Z : Switch H → Metric X}

omit [IsProbabilityMeasure μ] in
lemma contrast_zero (p : H → ℝ) (Z : Switch H → Metric X) (Q : Quartet X) :
    expect p (contrast p Z Q) = 0 := by
  change expect p (fun s => Q.eval (Z s - mean p Z)) = 0
  simp only [Quartet.eval,Pi.sub_apply,mean,expect_add,expect_sub,expect_const,sub_self,add_zero]

lemma CenteredError.total (b : CenteredError μ ε Q) (p : H → ℝ) (Z : Switch H → Metric X)
    (s : Switch H) (w : Ω) :
    Q.eval (Z s + ε w - observedMean μ ε p Z) = contrast p Z Q s + Q.eval (ε w) := by
  simp only [b.center,Quartet.eval,contrast,Pi.sub_apply,Pi.add_apply]
  ring

lemma CenteredError.second_total (b : CenteredError μ ε Q) (p : H → ℝ) (Z : Switch H → Metric X) :
    (observed μ ε p Z Q).v = (moments p Z Q).v + (errorMoments μ ε Q).v := by
  simp only [observed,b.total,b.pow2,expect_add,expect_const]
  rfl

lemma CenteredError.third_total (b : CenteredError μ ε Q) (p : H → ℝ) (Z : Switch H → Metric X) :
    (observed μ ε p Z Q).t = (moments p Z Q).t + (errorMoments μ ε Q).t := by
  simp only [observed,b.total,b.pow3,expect_add,expect_const,expect_smul,contrast_zero,mul_zero,
    add_zero]
  rfl

lemma CenteredError.fourth_total (b : CenteredError μ ε Q) (p : H → ℝ) (Z : Switch H → Metric X) :
    (observed μ ε p Z Q).q = (moments p Z Q).q +
      6 * (errorMoments μ ε Q).v * (moments p Z Q).v + (errorMoments μ ε Q).q := by
  simp only [observed,b.total,b.pow4,expect_add,expect_const,expect_smul,contrast_zero,mul_zero,
    add_zero]
  rfl

lemma CenteredError.cross_total (b : CenteredError μ ε Q) (p : H → ℝ) (Z : Switch H → Metric X) :
    (observed μ ε p Z Q).g = (moments p Z Q).g + (errorMoments μ ε Q).g := by
  funext xy
  have l (s : Switch H) (w : Ω) :
      (Z s + ε w - observedMean μ ε p Z) xy = Z s xy - mean p Z xy + ε w xy := by
    rw [b.center,Pi.sub_apply,Pi.add_apply]
    ring
  simp only [observed,b.total,l,b.mixed,expect_add,expect_const]
  rfl

/-- `prop:noise` Deconvolution for independent centered errors with known projected moments. -/
theorem Proof.deconvolve {X H Ω : Type} [Fintype H] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ε : Ω → Metric X)
    (p : H → ℝ) (Z : Switch H → Metric X) (Q : Quartet X) (b : CenteredError μ ε Q) :
    observedMean μ ε p Z = mean p Z ∧
      correct (observed μ ε p Z Q) (errorMoments μ ε Q) = moments p Z Q := by
  refine ⟨b.center p Z,?_⟩
  rw [correct,b.second_total,b.third_total,b.fourth_total,b.cross_total,
    add_sub_cancel_right,add_sub_cancel_right,add_sub_cancel_right]
  rw [sub_right_comm,add_sub_cancel_right,mul_right_comm (6 : ℝ),add_sub_cancel_right]

end
end DistanceMoments

module

public import RootBlob.ProcessNetwork

@[expose] public section

noncomputable section

namespace RootBlob.Process

variable {E : Type*} [Fintype E]

open MeasureTheory

namespace Network

variable [DecidableEq E] {Ω : Type*} [MeasurableSpace Ω]
variable (N : Network E Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- `thm:entrance` Both discordant probabilities equal half the residual mass. -/
theorem discordant (u v : E) :
    (∫ ω, N.raw ω N.order u v u v ∂μ) = (1 - N.matching μ u v) / 2 ∧
    (∫ ω, N.raw ω N.order u v v u ∂μ) = (1 - N.matching μ u v) / 2 := by
  have hd (ω : Ω) : N.raw ω N.order u v u v = (1 - N.raw ω N.order u u v v) / 2 := by
    rw [N.raw_eq]
    have h := (N.walk ω N.order).good.laws.resolution u u v v
    linarith
  have he (ω : Ω) : N.raw ω N.order u v v u = N.raw ω N.order u v u v := by
    rw [N.raw_eq]
    exact (N.walk ω N.order).good.laws.pair_right _ _ _ _
  have hi : Integrable (fun ω => N.raw ω N.order u u v v) μ := by
    simpa only [N.raw_eq] using N.integrable_run μ N.order u u v v
  simp only [he, hd, integral_div, integral_sub (integrable_const _) hi]
  simp [matching]

theorem stemmed_eq {u v : E} (huv : u ≠ v) (a b : ℝ) :
    N.stemmed μ u v a b = stemCF (N.matching μ u v) (a + b) := by
  have he (ω : Ω) : first u a (first v b (N.raw ω N.order)) u u v v =
      1 - Real.exp (-(a + b)) * (1 - N.raw ω N.order u u v v) := by
    simp [first, pairRate, matchRate, huv, huv.symm, Real.exp_add]
    ring
  have hi : Integrable (fun ω => N.raw ω N.order u u v v) μ := by
    simpa only [N.raw_eq] using N.integrable_run μ N.order u u v v
  have hj : Integrable (fun ω => 1 - N.raw ω N.order u u v v) μ :=
    (integrable_const (1 : ℝ)).sub hi
  simp only [stemmed, he]
  rw [integral_sub (integrable_const _) (hj.const_mul _),
    integral_const_mul, integral_sub (integrable_const _) hi]
  simp [stemCF, matching]

/-- `thm:root` Stem lengths strengthen the lower bound and determine the equality condition. -/
theorem stemmed_bounds {u v : E} (huv : u ≠ v) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 - 2 / 3 * Real.exp (-(a + b)) ≤ N.stemmed μ u v a b ∧
    N.stemmed μ u v a b < 1 ∧
    (N.stemmed μ u v a b = 1 / 3 ↔ a = 0 ∧ b = 0 ∧
      ∀ᵐ ω ∂μ, (N.walk ω N.order).Balanced (point u) (point v)) := by
  have hi := N.matching_interval μ u v
  have hs := Real.exp_pos (-(a + b))
  have he : Real.exp (-(a + b)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [N.stemmed_eq μ huv, stemCF, ← N.matching_criterion μ]
  have hl := mul_le_mul_of_nonneg_left hi.1 hs.le
  refine ⟨by linarith, sub_lt_self _ (mul_pos hs (sub_pos.mpr hi.2)), ?_⟩
  constructor
  · intro h
    have h₁ : Real.exp (-(a + b)) = 1 := by linarith
    rw [h₁] at h
    rw [Real.exp_eq_one_iff] at h₁
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, h⟩
    simp [h]

/-- `thm:root` The equivalent tree edge is unique, nonnegative and bounded by total length. -/
theorem effective_bounds (u v : E) :
    0 ≤ effective (N.matching μ u v) ∧
    effective (N.matching μ u v) ≤ (N.order.map N.length).sum ∧
    ∀ t : ℝ, 1 - 2 / 3 * Real.exp (-t) = N.matching μ u v ↔
      t = effective (N.matching μ u v) := by
  have hi := N.matching_interval μ u v
  have hu := (N.matching_bounds μ u v).2
  have hp : 0 < 3 / 2 * (1 - N.matching μ u v) := by linarith [hi.2]
  unfold effective
  refine ⟨neg_nonneg.mpr (Real.log_nonpos hp.le (by linarith [hi.1])), ?_, ?_⟩
  · rw [neg_le, ← Real.exp_le_exp, Real.exp_log hp]
    linarith
  · intro t
    conv_rhs => rw [← neg_eq_iff_eq_neg, ← Real.exp_injective.eq_iff, Real.exp_log hp]
    constructor <;> intro h <;> linarith

/-- `thm:root` The effective length is additive over separate stems. -/
theorem effective_stemmed {u v : E} (huv : u ≠ v) (a b : ℝ) :
    effective (N.stemmed μ u v a b) = a + b + effective (N.matching μ u v) := by
  have hp : 0 < 3 / 2 * (1 - N.matching μ u v) := by linarith [(N.matching_interval μ u v).2]
  rw [N.stemmed_eq μ huv, stemCF, effective, sub_sub_cancel]
  rw [mul_left_comm, Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp, effective]
  ring

end Network

end RootBlob.Process

module
public import YuleRates.Defs
@[expose] public noncomputable section
namespace YuleRates
lemma base_parameters (r : ℝ) (hr : 0 < r) (hc : r < 1/6) :
    0 < base r ∧ (base r)^2=(1-2*r)*(1-6*r) ∧ base r < 1-2*r ∧
    2*base r < damping r := by
  have h1 : 0 < 1-2*r := by linarith
  have h2 : 0 < 1-6*r := by linarith
  have hb : 0 < base r := Real.sqrt_pos.2 (mul_pos h1 h2)
  have he : (base r)^2=(1-2*r)*(1-6*r) := Real.sq_sqrt (mul_nonneg h1.le h2.le)
  have disc : (2-6*r)^2 - 4*(base r)^2 = 4*r*(2-3*r) := by rw [he]; ring
  have dp : 0 < 4*r*(2-3*r) := by
    have ht : 0 < 2-3*r := by linarith
    exact mul_pos (mul_pos (by norm_num) hr) ht
  refine ⟨hb, he, ?_, ?_⟩
  · by_contra! hn
    have opp := mul_nonneg (sub_nonneg.mpr hn) (add_nonneg hb.le h1.le)
    nlinarith [mul_pos h1 hr]
  · unfold damping
    by_contra! hn
    nlinarith [mul_nonneg (show 0 ≤ 2*base r-(2-6*r) by linarith)
      (show 0 ≤ 2*base r+(2-6*r) by linarith)]

lemma translated_equations (r b y z : ℝ) (hb : b^2=(1-2*r)*(1-6*r)) :
    biasFlow r (b+y) (2*r-z) = -z*(b+y) ∧
    -tieFlow (b+y) (2*r-z) = b*y-damping r*z+y^2/2-3*z^2/2 := by
  constructor <;> simp only [biasFlow, tieFlow, damping] <;> nlinarith


end YuleRates

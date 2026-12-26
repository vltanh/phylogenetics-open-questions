module
public import YuleFit.TailKernel
public import YuleFit.Envelopes
@[expose] public noncomputable section
namespace YuleFit
open scoped Interval

def tailRatio (a : ℝ) := (1-a)/a

def tailIntegral (c θ : ℝ) (k : ℕ) := ∫ z : ℝ in 0..1,tailPower c θ z*(1-z)^k

lemma tail_ratio_positive (a : ℝ) (ha : 0<a) (hb : a<1) : 0<tailRatio a :=
  div_pos (sub_pos.mpr hb) ha

lemma integral_tail_substitution (a θ : ℝ) (ha : 0<a) (hb : a<1) (k : ℕ) :
    (∫ u in a..1,u^θ*(1-u)^k) =
      (1-a)*a^θ*(1-a)^k*tailIntegral (tailRatio a) θ k := by
  have sub := intervalIntegral.smul_integral_comp_mul_add
    (f := fun u : ℝ => u^θ*(1-u)^k) (a := 0) (b := 1) (1-a) a
  simp only [smul_eq_mul,mul_zero,zero_add,mul_one,sub_add_cancel] at sub
  rw [← sub]
  have integrand :
      (∫ z : ℝ in 0..1,((1-a)*z+a)^θ*(1-((1-a)*z+a))^k) =
        (a^θ*(1-a)^k)*tailIntegral (tailRatio a) θ k := by
    rw [tailIntegral,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro z hz
    rw [Set.uIcc_of_le zero_le_one] at hz
    have positive : 0<1+tailRatio a*z := by
      have hc := tail_ratio_positive a ha hb
      nlinarith [mul_nonneg hc.le hz.1]
    have value : (1-a)*z+a=a*(1+tailRatio a*z) := by unfold tailRatio; field_simp; ring
    have gap : 1-((1-a)*z+a)=(1-a)*(1-z) := by ring
    change ((1-a)*z+a)^θ*(1-((1-a)*z+a))^k =
      (a^θ*(1-a)^k)*(tailPower (tailRatio a) θ z*(1-z)^k)
    rw [gap,value,Real.mul_rpow ha.le positive.le,mul_pow]
    unfold tailPower
    ring
  rw [integrand]
  ring

/-- The exact normalized mixture identity used before the manuscript's tail expansion. -/
lemma prob_tail_identity (a θ : ℝ) (ha : 0<a) (hb : a<1) (k : ℕ) :
    prob a θ k = a^(θ+1)*(1-a)^k*(1+H a θ*tailIntegral (tailRatio a) θ k) := by
  rw [prob,integral_tail_substitution a θ ha hb k,Real.rpow_add ha,Real.rpow_one]
  unfold H
  field_simp <;> ring

lemma tail_normalizer_positive (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) (k : ℕ) :
    0<1+H a θ*tailIntegral (tailRatio a) θ k := by
  have p := prob_positive_core a θ ha hb hθ k
  rw [prob_tail_identity a θ ha hb k] at p
  exact (mul_pos_iff_of_pos_left (by positivity : 0<a^(θ+1)*(1-a)^k)).mp p

end YuleFit

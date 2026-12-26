module
public import HitSpectrum.Kernel
@[expose] public noncomputable section
namespace HitSpectrum
open Finset Real Filter Topology
open scoped Classical Matrix

theorem tail (x : ℝ) (hx : 0 ≤ x) : 1 - (1+x+x^2/2)*exp (-x) ≤ x^3/6 := by
  apply sub_nonneg.mp
  refine fromZero (fun t => t^3/6 - (1 - (1+t+t^2/2)*exp (-t)))
    (fun t => t^2/2*(1-exp (-t))) (by norm_num) ?_ ?_ x hx
  · intro t _
    have d := hasDerivAt_id' t
    have f := ((d.const_add 1).add ((d.pow 2).div_const 2)).mul d.neg.exp
    convert ((d.pow 3).div_const 6).sub (f.const_sub 1) using 1
    simp only [Pi.add_apply,Pi.neg_apply,Pi.pow_apply]
    ring
  intro t ht
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr ht)))

theorem eventBound (x a b p q : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b)
    (hp : p ≤ 1) (hq : 0 ≤ q)
    (left : p ≤ a*((1+x)*exp (-x)) + b*(x^2/2*exp (-x)) + (1-(1+x+x^2/2)*exp (-x)))
    (right : a*exp (-(x^2/2)) + b*(x^2/2*exp (-(x^2/2))) ≤ q) :
    p - q ≤ x^3/2 := by
  rcases le_or_gt x 2 with small|big
  · obtain ⟨l,r⟩ := oneSite x hx small
    have d := mul_le_mul_of_nonneg_left l ha
    have e := mul_le_mul_of_nonneg_left r hb
    have u := mul_le_mul_of_nonneg_right ha' (show 0 ≤ x^3/3 by positivity)
    linarith only [d,e,u,tail x hx,left,right]
  have h : (2:ℝ)^3 ≤ x^3 := by gcongr
  linarith

theorem exceptional {J : Type} [Fintype J] (x : J → ℝ)
    (s : Finset J) (m : ℝ) (bound : ∀ j ∈ s, x j ≤ m) (pos : 0 ≤ m) :
    (∑ j ∈ s, x j^3)/2 ≤ m*(∑ j, x j^2)/2 := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun j _ _ => by positivity))
  apply sum_le_sum
  intro j hj
  rw [pow_succ',mul_comm, mul_comm m]
  exact mul_le_mul_of_nonneg_left (bound j hj) (sq_nonneg _)

theorem moment (m t a b : ℝ) (hm : 0 ≤ m) (ht : 0 ≤ t)
    (h : a^2 ≤ 2*t^2) (g : b ≤ 2*t^2) :
    (2*m*a+b)/2 ≤ 2*t*m+t^2 := by
  have l : a ≤ 2*t := by nlinarith
  nlinarith

theorem variation {J : Type} [Fintype J] (x : J → ℝ) (t m q c a b d : ℝ)
    (hm : 0 ≤ m) (ht : 0 ≤ t) (hq : 0 ≤ q) (h : a^2 ≤ 2*t^2) (g : b ≤ 2*t^2)
    (cov : c ≤ t*m+t^2)
    (coupling : d ≤ 2*q*c + q*((2*m*a+b)/2) + (∑ j, x j^3)/2) :
    d ≤ q*(4*t*m+3*t^2) + (∑ j, x j^3)/2 := by
  linarith only [coupling,mul_le_mul_of_nonneg_left cov hq,
    mul_le_mul_of_nonneg_left (moment m t a b hm ht h g) hq]

end HitSpectrum

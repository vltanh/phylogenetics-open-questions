module
public import FragmentRates.Inv
@[expose] public noncomputable section
namespace FragmentRates
open Polynomial Finset

theorem one_link (r k a s z : ℝ) (d : ℕ) (nr : 1-r*z ≠ 0)
    (ng : 1-k*((1-r)*z/(1-r*z)) ≠ 0) :
    (denom r k).eval z *
      (a + ((1-s-a)*((1-r)*z/(1-r*z))+s*z^(d+1)) *
        ((1-k)/(1-k*((1-r)*z/(1-r*z))))) = (kernel r k a s d).eval z := by
  simp [kernel,immortal,denom,theta]
  have e : 1 - (r+k*(1-r))*z = (1-r*z)*(1-k*((1-r)*z/(1-r*z))) := by
    field_simp
    ring
  rw [mul_add, e, mul_assoc (1-r*z) _ (_ * _), mul_left_comm (1-k*((1-r)*z/(1-r*z))),
    mul_div_cancel₀ _ ng, ← e]
  field_simp
  ring

theorem pole (r k : ℝ) (hr : 0 ≤ r) (tr : r < 1) (hk : 0 < k) :
    0 < (theta r k)⁻¹ ∧ (denom r k).eval (theta r k)⁻¹ = 0 ∧
      0 < 1-r*(theta r k)⁻¹ := by
  have e : r < theta r k := by unfold theta; nlinarith
  have h := hr.trans_lt e
  refine ⟨inv_pos.mpr h,?_,?_⟩
  · simp [denom,h.ne']
  rw [sub_pos,← div_eq_mul_inv,div_lt_one h]
  exact e

theorem positive (r k a s : ℝ) (d : ℕ) (hr : 0 ≤ r) (tr : r < 1) (hk : 0 < k)
    (tk : k < 1) (hs : 0 < s) (ha : 0 ≤ 1-s-a) :
    0 < (kernel r k a s d).eval (theta r k)⁻¹ := by
  obtain ⟨x,y,z⟩ := pole r k hr tr hk
  have u := sub_pos.mpr tk
  have v := sub_pos.mpr tr
  simp only [kernel,immortal,eval_add,eval_mul,eval_C,eval_pow,eval_X,eval_sub,eval_one,
    y,mul_zero,zero_add]
  positivity

theorem ancestral (r k a s : ℝ) (hr : 0 ≤ r) (tr : r < 1) (hk : 0 < k)
    (tk : k < 1) (hs : 0 < s) (ha : 0 ≤ 1-s-a) (pa : 0 < a) (l u : List Block)
    (empty : (1-k)*a^l.length = (1-k)*a^u.length)
    (len : lengths (kernel r k a s) l = lengths (kernel r k a s) u)
    (mark : marks (denom r k) (kernel r k a s) l =
      marks (denom r k) (kernel r k a s) u) : l = u := by
  obtain ⟨x,y,_⟩ := pole r k hr tr hk
  have nb : denom r k ≠ 0 := by
    intro h
    have g := congrArg (Polynomial.eval (0:ℝ)) h
    simp [denom] at g
  have n := (pow_right_strictAnti₀ pa (by linarith : a < 1)).injective
    (mul_left_cancel₀ (sub_pos.mpr tk).ne' empty)
  exact identify _ _ _ x.ne' y nb (fun j => (positive r k a s j hr tr hk tk hs ha).ne')
    _ _ n len mark

theorem rate_base (p t g h : ℝ) (x y : Bool) (l : 0 < p) (u : p < 1) (ht : 0 < t)
    (e : contrast p t g x = contrast p t h y) : x = y ∧ g = h := by
  have a := Real.exp_pos (-g*t)
  have b := Real.exp_pos (-h*t)
  have v := sub_pos.mpr u
  cases x <;> cases y <;> simp [contrast,ht.ne',l.ne',v.ne'] at e ⊢
  · exact e
  · linarith [mul_pos l (Real.exp_pos (-(g*t))), mul_pos v (Real.exp_pos (-(h*t)))]
  · linarith [mul_pos l (Real.exp_pos (-(h*t))), mul_pos v (Real.exp_pos (-(g*t)))]
  exact e

end FragmentRates

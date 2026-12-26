module
public import FragmentRates.Top
@[expose] public noncomputable section
namespace FragmentRates
open Finset

theorem centered (p x : ℝ) :
    (p+x)*(1-p)^2 + (1-(p+x))*(-p)^2 = p*(1-p)+(1-2*p)*x := by ring

theorem inserted (n : ℕ) (cross : Fin n → Fin n → ℝ) (p : ℝ) (speed : Fin n → ℝ)
    (diag : ∀ i, cross i i = p*(1-p)*speed i^2)
    (off : ∀ i j, i ≠ j → cross i j = 0) :
    (∑ i, ∑ j, cross i j) = p*(1-p)*∑ i, speed i^2 := by
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single_of_mem i (mem_univ i) (fun j _ h => off i j h.symm),diag]

theorem cherry (mass p q x y s root joint : ℝ) (hm : 0 < mass)
    (hp : 0 < p) (hl : p < 1) (hs : 0 < s)
    (e : joint = s^2*(root+mass*(p*(1-p))*(q*x+(1-q)*y))) :
    (joint/s^2-root)/(mass*p*(1-p)) = q*x+(1-q)*y := by
  rw [e,mul_div_cancel_left₀ _ (pow_ne_zero _ hs.ne'),add_sub_cancel_left,
    div_eq_iff (mul_ne_zero (mul_ne_zero hm.ne' hp.ne') (sub_pos.mpr hl).ne')]
  ring

theorem variance (x y q : ℝ) :
    q*x^2+(1-q)*y^2 - (q*x+(1-q)*y)^2 = q*(1-q)*(x-y)^2 := by ring

theorem detect (x y q : ℝ) (hq : 0 < q) (hl : q < 1) :
    0 < q*x^2+(1-q)*y^2 - (q*x+(1-q)*y)^2 ↔ x ≠ y := by
  rw [variance]
  have h := mul_pos hq (sub_pos.mpr hl)
  exact ⟨fun p e => by simp [e] at p,fun e => mul_pos h (sq_pos_of_ne_zero (sub_ne_zero.mpr e))⟩

theorem mixture (x y q a b c : ℝ) (ha : a = q*x+(1-q)*y)
    (hb : b = q*x^2+(1-q)*y^2) (hc : c = q*x^3+(1-q)*y^3)
    (hv : 0 < b-a^2) :
    (c-a*b)/(b-a^2) = x+y ∧ (x+y)*a-b = x*y ∧ (a-y)/(x-y) = q := by
  have h : x ≠ y := by
    intro e
    rw [ha,hb,variance,e,sub_self] at hv
    norm_num at hv
  refine ⟨(div_eq_iff hv.ne').mpr ?_,?_,(div_eq_iff (sub_ne_zero.mpr h)).mpr ?_⟩
  · rw [ha,hb,hc]
    ring
  · rw [ha,hb]
    ring
  rw [ha]
  ring

theorem double_time (c t first second : ℝ) (hc : 0 < c) (ht : 0 < t) (hl : t < 1)
    (h : first = c/(1-t)) (f : second = c/(1-t^2)) :
    first/second-1 = t ∧ first*(1-t) = c := by
  have w : 0 < 1-t^2 := by nlinarith
  have v := sub_pos.mpr hl
  rw [h,f,div_mul_cancel₀ _ v.ne']
  constructor
  · field_simp
    ring
  rfl

end FragmentRates

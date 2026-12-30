module

public import SpectralRecovery.SiteGraph

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery.Switch
noncomputable section
open scoped Classical

open Mode

theorem partial_formula (k m : ℝ) (hk : 0 < k) (hm : 0 < m) (n : ℕ) :
    partialMerger k m n = k/(k+m) * (1 - (decay k*decay m)^n) := by
  have hne : -(k+m) ≠ 0 := neg_ne_zero.mpr (by positivity)
  rw [partialMerger,intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left
    Real.exp hne,integral_exp,mul_zero,Real.exp_zero,smul_eq_mul]
  rw [decay,decay,← Real.exp_add,← Real.exp_natCast_mul,← neg_add, mul_comm (n:ℝ),inv_neg]
  ring

/-- `lem:score` The waiting integrals for the exceptional calendars have an explicit expression. -/
theorem term_formula (k m : ℝ) (hk : 0 < k) (hm : 0 < m) (e l : ℕ) :
    term k m e l = base₃ k m *
    ((1-(decay k*decay m)^e) * ((decay m^l)^2+(decay m^12)^2)/2 +
      decay k^e * decay m^l * (decay m^12)^2) := by
  rw [term,partial_formula _ _ hk hm,partial_formula _ _ hk hm,base₃]
  ring

theorem grouped (k m : ℝ) (f : List ℕ → ℝ) :
    meanSite k m false f - meanSite k m true f =
      (term k m 2 5 - term k m 2 6 - term k m 1 5 + term k m 1 6) / 36 := by
  let d := fun p => evaluation k m false f p - evaluation k m true f (mate p)
  have h (x : Mode) : (∑ p with mode p = x, d p) =
      if x = regular then 0 else 6 * (term k m (early x) (late false x) -
          term k m (early x) (late true x)) := by
    split
    · rename_i hr
      subst x
      apply Finset.sum_eq_zero
      intro p hp
      have hmode := (Finset.mem_filter.mp hp).2
      have hs : calendar false p = calendar true (mate p) := by
        simpa [classCheck,hmode] using mode_calendar p
      simp [d,evaluation,mate_mode,hmode,hs]
    rename_i hx
    have e (p : Triple) (hp : p ∈ Finset.univ.filter (fun p => mode p = x)) :
        d p = term k m (early x) (late false x) - term k m (early x) (late true x) := by
      simp [d,evaluation,mate_mode,(Finset.mem_filter.mp hp).2,hx]
    rw [Finset.sum_congr rfl e,Finset.sum_const,mode_count _ hx,nsmul_eq_mul]
    norm_num
  have diff : meanSite k m false f - meanSite k m true f = (∑ p, d p)/216 := by
    rw [meanSite,meanSite,← sub_div]
    simp only [d, Finset.sum_sub_distrib]
    have h' : (∑ p, evaluation k m true f (mate p)) = ∑ p, evaluation k m true f p :=
      Equiv.sum_comp (mate_involution.toPerm mate) (evaluation k m true f)
    rw [h']
  have members : (Finset.univ : Finset Mode) = {regular,xu,xv,yu,yv} := by decide
  rw [diff,← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := mode)
    (fun i _ => Finset.mem_univ _) d]
  simp_rw [h]
  rw [members]
  simp [early,late]
  ring

theorem positive_factor (a b : ℝ) (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1) :
    0 < (1-a*b)*(b^6+b^7) - (1-a)*(2*b^24) := by
  have h : 1-a < 1-a*b := by nlinarith
  have g : 2*b^24 < b^6+b^7 := by
    linarith [pow_right_strictAnti₀ hb hb' (show 6 < 24 by decide),
      pow_right_strictAnti₀ hb hb' (show 7 < 24 by decide)]
  exact sub_pos.mpr (mul_lt_mul h g.le (by positivity) (by linarith))

/-- `thm:site` A single character product distinguishes the switched pair at every positive clock and common coalescent rate. -/
theorem one_site (k m : ℝ) (hk : 0 < k) (hm : 0 < m) (f : List ℕ → ℝ) :
    meanSite k m true f < meanSite k m false f := by
  rw [← sub_pos,grouped]
  simp only [term_formula _ _ hk hm]
  let a := decay k
  let b := decay m
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  have ha' : a < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hk)
  have hb' : b < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hm)
  have h := positive_factor a b ha ha' hb hb'
  have hbase : 0 < base₃ k m := by unfold base₃ base₂; positivity
  calc
    _ = base₃ k m * a * b^5 * (1-b) *
          ((1-a*b)*(b^6+b^7) - (1-a)*(2*b^24))/72 := by unfold a b; ring
    _ > 0 := by have h' := sub_pos.mpr hb'; positivity

end
end SpectralRecovery.Switch

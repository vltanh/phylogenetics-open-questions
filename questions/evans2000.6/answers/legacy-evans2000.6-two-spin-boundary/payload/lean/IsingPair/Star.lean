module
public import IsingPair.Marginal
import Mathlib.Tactic
public section
namespace IsingPair

/-- A ferromagnetic three-terminal factor admits a latent symmetric-spin star. -/
theorem star_factor {b c t : ℝ} (hb : 0<b) (hc : 0<c) (ht : 0<t)
    (hbc : b*c≤t) (hbt : b*t≤c) (hct : c*t≤b) :
    ∃ a d e : ℝ, a ∈ Set.Icc 0 1 ∧ d ∈ Set.Icc 0 1 ∧ e ∈ Set.Icc 0 1 ∧
      ∀ x y z : Bool, atom b c t x y z =
        (∑ s : Bool, (1+a*spin s*spin x)*(1+d*spin s*spin y)*(1+e*spin s*spin z))/16 := by
  let a := Real.sqrt (b*c/t)
  have pos : 0<a := Real.sqrt_pos.mpr (div_pos (mul_pos hb hc) ht)
  have sq : a^2=b*c/t := Real.sq_sqrt (div_nonneg (mul_nonneg hb.le hc.le) ht.le)
  have h1 : a≤1 := by have := (div_le_one ht).mpr hbc; nlinarith
  have hb' : b^2 ≤ b*c/t := by
    rw [le_div_iff₀ ht]; nlinarith [mul_le_mul_of_nonneg_left hbt hb.le]
  have hc' : c^2 ≤ b*c/t := by
    rw [le_div_iff₀ ht]; nlinarith [mul_le_mul_of_nonneg_left hct hc.le]
  have db : b/a ≤ 1 := (div_le_one pos).mpr (by nlinarith only [hb',sq,pos,hb])
  have ec : c/a ≤ 1 := (div_le_one pos).mpr (by nlinarith only [hc',sq,pos,hc])
  have prodEq : b/a*(c/a)=t := by
    have s := (eq_div_iff ht.ne').mp sq
    field_simp [pos.ne']
    nlinarith only [s]
  refine ⟨a,b/a,c/a,⟨pos.le,h1⟩,⟨div_nonneg hb.le pos.le,db⟩,⟨div_nonneg hc.le pos.le,ec⟩,?_⟩
  intro x y z
  have ad : a*(b/a)=b := by field_simp
  have ae : a*(c/a)=c := by field_simp
  unfold atom
  simp only [Fintype.sum_bool,spin,Bool.false_eq_true,ite_false,ite_true,mul_one,mul_neg_one]
  generalize xv : (if x = true then (1:ℝ) else -1) = X
  generalize yv : (if y = true then (1:ℝ) else -1) = Y
  generalize zv : (if z = true then (1:ℝ) else -1) = Z
  linear_combination (norm := ring) -(X*Y/8)*ad -(X*Z/8)*ae -(Y*Z/8)*prodEq

/-- Simultaneous local replacements preserve the unnormalized marginal after
summing over one fresh binary hidden spin for each replaced block. -/
theorem glue_factors {I : Type*} [Fintype I] [DecidableEq I] (F : I → ℝ) (G : I → Bool → ℝ)
    (local_eq : ∀ i, F i = ∑ s, G i s) :
    (∏ i, F i) = ∑ hidden : I → Bool, ∏ i, G i (hidden i) := by
  simp_rw [local_eq]
  exact Fintype.prod_sum _

end IsingPair

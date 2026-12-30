module

public import SweepTracts.Killed

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts


variable {S : Type*} [Fintype S]

/-- `prop:killed` First-refresh integral with exponential holding distance. -/
theorem refresh_integral (q : S → S → ℝ) (C : S → Bool) (z : ℝ)
    (hq : ∀ x y, 0 ≤ q x y) (hz : 0 ≤ z) (he : escape q C) (r f : S → ℝ) :
    killed q C z r f ↔ ∀ x, f x =
      if C x then
        ∫ t in Set.Ioi (0:ℝ), Real.exp (-((∑ y, q x y) + z) * t) *
          (r x + ∑ y, q x y * f y)
      else r x := by
  rw [first_refresh]
  apply forall_congr'
  intro x
  cases hx : C x
  · simp
  obtain ⟨y,hy,hh⟩ := he x
  obtain h | ⟨a,ha,_⟩ := hh.cases_head
  · subst y
    simp [hx] at hy
  have hs := Finset.single_le_sum (s := Finset.univ) (fun i _ => hq x i) (Finset.mem_univ a)
  have hp : 0 < (∑ y, q x y) + z := lt_of_lt_of_le (lt_of_lt_of_le ha hs)
    (le_add_of_nonneg_right hz)
  simp only [↓reduceIte,integral_mul_const,integral_exp_mul_Ioi (neg_lt_zero.mpr hp),mul_zero,
    Real.exp_zero,neg_div_neg_eq,one_div,inv_mul_eq_div]
  rw [eq_div_iff hp.ne', mul_comm]

/-- `prop:killed` Mean and transform under conditionally independent directions. -/
theorem two_sides (ν : S → ℝ) (μ : S → Measure ℝ)
    (hp : ∀ x, IsProbabilityMeasure (μ x))
    (hi : ∀ x, Integrable (fun y => y) (μ x)) (u F : S → ℝ) (z : ℝ)
    (hu : ∀ x, (∫ y, y ∂μ x) = u x)
    (hf : ∀ x, (∫ y, Real.exp (-z*y) ∂μ x) = F x) :
    (∑ x, ν x * ∫ a, ∫ b, a + b ∂μ x ∂μ x) = 2 * mean ν u ∧
    (∑ x, ν x * ∫ a, ∫ b, Real.exp (-z*(a+b)) ∂μ x ∂μ x) =
      mean ν (fun x => (F x)^2) := by
  constructor
  · rw [mean,Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have := hp x
    have h (a : ℝ) : (∫ b, a+b ∂μ x) = a+u x := by
      rw [integral_add (integrable_const _) (hi x),hu]
      simp
    simp_rw [h]
    rw [integral_add (hi x) (integrable_const _),hu]
    simp
    ring
  · refine Finset.sum_congr rfl fun x _ => ?_
    simp_rw [mul_add,Real.exp_add,integral_const_mul,integral_mul_const,hf,sq]

end SweepTracts

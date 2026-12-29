module

public import CalibratedDates.GallDefs

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace CalibratedDates

open MeasureTheory ProbabilityTheory Real

variable {p q : Gall} {s : ℕ}

theorem laplace_range (s : ℕ) : InRange (laplace s) := by
  intro x
  refine ⟨(exp_pos _).le, exp_le_one_iff.mpr ?_⟩
  exact mul_nonpos_of_nonpos_of_nonneg (by simp) (le_max_left _ _)

theorem meet_transform {β t : ℝ} (hb : 0 < β) (ht : 0 ≤ t) (s : ℕ) :
    (1+s*β)*meet β t (laplace s) = stamp β t ^ s := by
  have h : -(1+(s:ℝ)*β) < 0 := by exact neg_neg_of_pos (by positivity)
  have he : meet β t (laplace s) =
      ∫ u in Set.Ioi (0:ℝ), stamp β t ^ s * exp (-(1+(s:ℝ)*β)*u) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : 0 < u := hu
    rw [laplace, max_eq_right (by positivity : 0 ≤ β*(t+u)), stamp, ← exp_natCast_mul,
      ← exp_add, ← exp_add]
    congr 1
    ring
  rw [he,integral_const_mul,integral_exp_mul_Ioi h,mul_zero,exp_zero]
  have hp := ne_of_lt h
  field_simp

theorem before_transform {β τ : ℝ} (hb : 0 < β) (ht : 0 ≤ τ) (s : ℕ) :
    (1+s*β)*before β τ (laplace s) = 1-exp (-τ)*stamp β τ^s := by
  have h : -(1+(s:ℝ)*β) < 0 := by exact neg_neg_of_pos (by positivity)
  have he : before β τ (laplace s) =
      ∫ u in (0:ℝ)..τ, exp (-(1+(s:ℝ)*β)*u) := by
    rw [before, intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu' : 0 < u := hu.1
    rw [laplace,max_eq_right (by positivity : 0 ≤ β*u),←exp_add]
    congr 1
    ring
  rw [he,intervalIntegral.integral_comp_mul_left exp h.ne, integral_exp,
    mul_zero,exp_zero,smul_eq_mul, stamp, ←exp_natCast_mul,←exp_add]
  rw [show -τ+(s:ℝ)*(-β*τ) = -(1+s*β)*τ by ring]
  field_simp
  ring

theorem sister_transform {β r t g : ℝ} (hb : 0 < β) (hr : 0 ≤ r) (ht : 0 ≤ t) (s : ℕ) :
    (1+s*β) * sister β r t g (laplace s) = affineMoment β r t g s := by
  unfold sister affineMoment
  linear_combination g * meet_transform hb ht s + (1-g) * meet_transform hb hr s

theorem hybrid_transform {β r τ g : ℝ} (hb : 0 < β) (hr : 0 ≤ r) (ht : 0 ≤ τ) :
    (1+β) * twin β r τ g (laplace 1) = 1-delay β r τ g := by
  have a := before_transform hb ht 1
  have b := meet_transform hb ht 1
  have c := meet_transform hb hr 1
  simp only [Nat.cast_one,one_mul,pow_one] at a b c
  unfold twin delay
  linear_combination a + exp (-τ)*(1-splitChance g)*b + exp (-τ)*splitChance g*c

end CalibratedDates

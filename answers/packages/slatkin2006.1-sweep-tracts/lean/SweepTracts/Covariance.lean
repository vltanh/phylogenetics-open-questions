module

public import SweepTracts.Spectral
public import SweepTracts.Energy

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

private theorem atom_square (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (J : Finset I) (x z : I → A) :
    (∑ y, atom w J y x * atom w J z y) = atom w J z x := by
  let u (i : I) (a : A) :=
    (if i ∈ J then (if x i = a then (1 : ℝ) else 0) - w i a else w i a)
      * component w J z i a
  have hu (i) : ∑ a, u i a = component w J z i (x i) := by
    by_cases hi : i ∈ J
    · have hz : ∑ a, w i a * component w J z i a = 0 := by
        simp [component, hi, mul_sub, Finset.sum_sub_distrib, mul_ite, ← Finset.sum_mul, hw]
      simp only [u, ite_eq_left hi, sub_mul, Finset.sum_sub_distrib, hz, ite_mul]
      simp
    · simp [u, component, hi, ← Finset.sum_mul, hw]
  have hprod (y : I → A) : atom w J y x * atom w J z y = ∏ i, u i (y i) := by
    rw [atom, atom, ← Finset.prod_mul_distrib]
    rfl
  simp_rw [hprod]
  rw [← Fintype.prod_sum u]
  simp_rw [hu]
  rfl

omit [Fintype A] in
private theorem atom_balance (w : I → A → ℝ) (J : Finset I) (x y : I → A) :
    productLaw w x * atom w J y x = productLaw w y * atom w J x y := by
  unfold productLaw atom
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : x i = y i
  · simp [component, h]
  by_cases hi : i ∈ J <;> simp [component, hi, h, Ne.symm h, mul_comm]

private theorem level_square (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (f : (I → A) → ℝ) (J : Finset I) :
    ∑ x, productLaw w x * f x * level w f J x =
      ∑ x, productLaw w x * (level w f J x)^2 := by
  have hh (x : I → A) : ∑ y, atom w J y x * level w f J y = level w f J x := by
    simp only [level, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, atom_square w hw]
  calc
    _ = ∑ x, ∑ y, productLaw w x * f x * (atom w J y x * level w f J y) := by
      simp_rw [← Finset.mul_sum, hh]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [sq, ← mul_assoc]
      conv_rhs => lhs; rhs; unfold level
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      linear_combination (f y * level w f J x) * atom_balance w J y x

/-- `prop:profile` Nonnegative squared coefficients for neutral linkage. -/
theorem covariance_series (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (C : (I → A) → Bool) (p t : ℝ) :
    neutralCov (productLaw w) C p (future w (centered C p)) t =
      ∑ J : Finset I, Real.exp (-(J.card:ℝ) * t) *
        ∑ x, productLaw w x * (level w (centered C p) J x)^2 := by
  simp only [neutralCov, reset_expansion, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [← Finset.mul_sum, ← level_square w hw, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

private theorem integrable_component (w : I → A → ℝ) (f : (I → A) → ℝ)
    (hf : mean (productLaw w) f = 0) (x : I → A) (J : Finset I) :
    IntegrableOn (fun t => Real.exp (-(J.card : ℝ)*t) * level w f J x)
      (Set.Ioi 0) := by
  by_cases hJ : J = ∅
  · simp [hJ, level_mean, hf]
  · have hpos : (0 : ℝ) < J.card := by
      exact_mod_cast Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hJ)
    exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos hpos) 0).mul_const _

theorem potential_as_integral (w : I → A → ℝ) (f : (I → A) → ℝ)
    (hf : mean (productLaw w) f = 0) (x : I → A) :
    (∫ t in Set.Ioi (0 : ℝ), future w f t x) = potential w f x := by
  simp_rw [reset_expansion]
  rw [integral_finsetSum _ (fun J _ => integrable_component w f hf x J)]
  refine Finset.sum_congr rfl fun J _ => ?_
  by_cases hJ : J = ∅
  · simp [hJ, level_mean, hf]
  · have hpos : (0 : ℝ) < J.card := by
      exact_mod_cast Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hJ)
    rw [integral_mul_const, integral_exp_mul_Ioi (neg_neg_of_pos hpos)]
    simp

/-- `prop:potential` Mean reach bounded by integrated covariance. -/
theorem integrated_covariance (w : I → A → ℝ)
    (hw : ∀ i a, 0 ≤ w i a) (hw₁ : ∀ i, ∑ a, w i a = 1)
    (C : (I → A) → Bool) (p : ℝ) (u : (I → A) → ℝ)
    (hp : mean (productLaw w) (centered C p) = 0)
    (hu : killed (jump w) C 0 (fun x => if C x then 1 else 0) u) :
    (1-p)^2 * mean (productLaw w) u ≤
      ∫ t in Set.Ioi (0 : ℝ), neutralCov (productLaw w) C p (future w (centered C p)) t := by
  have h := neutral_energy_bound _ _ C u _ p (jump_reversible w hw) hu
    (poisson w hw₁ _ hp)
  have hi (x : I → A) : IntegrableOn (fun t => productLaw w x * centered C p x *
      future w (centered C p) t x) (Set.Ioi 0) := by
    simp_rw [reset_expansion]
    exact (integrable_finsetSum _ (fun J _ =>
      integrable_component w _ hp x J)).const_mul _
  unfold neutralCov
  rw [integral_finsetSum _ (fun x _ => hi x)]
  simp_rw [integral_const_mul, potential_as_integral w _ hp]
  exact h

end SweepTracts

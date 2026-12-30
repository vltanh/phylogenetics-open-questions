module

public import SweepTracts.Refresh

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

omit [Fintype A] in
private theorem atom_expansion (w : I → A → ℝ) (t : ℝ) (x y : I → A) :
    reset w t x y =
      ∑ J : Finset I, Real.exp (-(J.card:ℝ) * t) * atom w J y x := by
  let f (i : I) := (if x i = y i then (1:ℝ) else 0) - w i (y i)
  have he (i) : resetProb w t x y i =
      Real.exp (-t) * f i + w i (y i) := by
    unfold resetProb f
    split <;> ring
  simp only [reset, he, Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun J _ => ?_
  have hj : atom w J y x = (∏ i ∈ J, f i) * ∏ i ∈ Finset.univ \ J, w i (y i) := by
    unfold atom
    rw [← Finset.prod_sdiff (Finset.subset_univ J), mul_comm]
    congr 1
    · exact Finset.prod_congr rfl (fun i hi => by simp [component, f, hi])
    · exact Finset.prod_congr rfl (fun i hi => by simp [component, (Finset.mem_sdiff.mp hi).2])
  rw [hj, Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_natCast_mul,
    mul_neg, neg_mul, mul_assoc]

/-- `lem:product` Exponential expansion over subsets of rows. -/
theorem reset_expansion (w : I → A → ℝ) (f : (I → A) → ℝ) (t : ℝ) (x : I → A) :
    future w f t x =
      ∑ J : Finset I, Real.exp (-(J.card:ℝ) * t) * level w f J x := by
  simp only [future, atom_expansion, Finset.sum_mul, mul_assoc, level, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem level_mean (w : I → A → ℝ) (f : (I → A) → ℝ) (x : I → A) :
    level w f ∅ x = mean (productLaw w) f := by
  simp [level, atom, component, mean, productLaw]

theorem level_sum (w : I → A → ℝ) (f : (I → A) → ℝ) (x : I → A) :
    ∑ J : Finset I, level w f J x = f x := by
  simpa using (reset_expansion w f 0 x).symm.trans (reset_zero w f x)

omit [Fintype A] in
private theorem update_atom (w : I → A → ℝ) (J : Finset I) (y x : I → A) (i : I) (a : A) :
    atom w J y (Function.update x i a) =
      component w J y i a *
        ∏ j ∈ Finset.univ.erase i, component w J y j (x j) := by
  unfold atom
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1])

private theorem jump_atom (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (J : Finset I) (y x : I → A) (i : I) :
    ∑ a, w i a * (atom w J y x - atom w J y (Function.update x i a)) =
      if i ∈ J then atom w J y x else 0 := by
  by_cases hi : i ∈ J
  · have hz : ∑ a, w i a * component w J y i a = 0 := by
      simp [component, hi, mul_sub, Finset.sum_sub_distrib, mul_ite,
        ← Finset.sum_mul, hw]
    simp_rw [mul_sub, Finset.sum_sub_distrib, update_atom, ← mul_assoc,
      ← Finset.sum_mul, hz, hw, ite_eq_left hi, zero_mul, one_mul, sub_zero]
  · have he (a : A) : atom w J y (Function.update x i a) = atom w J y x := by
      have hh := update_atom w J y x i (x i)
      rw [Function.update_eq_self] at hh
      rw [update_atom, hh]
      simp [component, hi]
    simp [he, hi]

theorem lap_sum {K S : Type*} [Fintype S] [Fintype K] (q : S → S → ℝ)
    (f : K → S → ℝ) (c : K → ℝ) (x : S) :
    lap q (fun x => ∑ k, c k * f k x) x =
      ∑ k, c k * lap q (f k) x := by
  simp only [lap, ← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- `lem:product` Laplacian eigenvalues of the row expansion. -/
theorem level_eigenvalue (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (f : (I → A) → ℝ) (J : Finset I) (x : I → A) :
    lap (jump w) (level w f J) x = (J.card:ℝ) * level w f J x := by
  have he (y) : lap (jump w) (atom w J y) x = (J.card:ℝ) * atom w J y x := by
    rw [jump_lap]
    simp_rw [jump_atom w hw, Fintype.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
  have hm : level w f J = fun x => ∑ y, f y * atom w J y x := by
    ext z
    exact Finset.sum_congr rfl fun y _ => mul_comm _ _
  rw [hm, lap_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun y _ => by rw [he]; ring)

/-- `prop:potential` Solution of the Poisson equation for centered scores. -/
theorem poisson (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (f : (I → A) → ℝ) (hf : mean (productLaw w) f = 0) (x : I → A) :
    lap (jump w) (potential w f) x = f x := by
  unfold potential
  rw [lap_sum, ← level_sum w f x]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [level_eigenvalue w hw]
  by_cases hJ : J = ∅
  · simp [hJ, level_mean, hf]
  · have hne : (J.card:ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr (Finset.ne_empty_iff_nonempty.mp hJ)
    rw [inv_mul_cancel_left₀ hne]

end SweepTracts

module

public import SweepTracts.MosaicDefs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

omit [DecidableEq A] in
theorem product_mass (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1) :
    ∑ x, productLaw w x = 1 := by
  simpa [productLaw, hw] using (Fintype.prod_sum w).symm

private theorem single_refresh (w : I → A → ℝ) (x y : I → A) (i : I) :
    (∑ a, if Function.update x i a = y then w i a else 0) =
      if ∀ j, j ≠ i → x j = y j then w i (y i) else 0 := by
  classical
  by_cases h : ∀ j, j ≠ i → x j = y j
  · rw [ite_eq_left h]
    have he (a : A) : Function.update x i a = y ↔ a = y i :=
      Function.update_eq_iff.trans (and_iff_left h)
    simp [he]
  · simp [Function.update_eq_iff, h]

theorem row_replace_balance (w v : I → A → ℝ) (x y : I → A) (i : I)
    (h : ∀ j, j ≠ i → w j = v j) :
    productLaw w x * (∑ a, if Function.update x i a = y then v i a else 0) =
    productLaw v y * (∑ a, if Function.update y i a = x then w i a else 0) := by
  simp only [single_refresh]
  have hs : (∀ j, j ≠ i → y j = x j) ↔ ∀ j, j ≠ i → x j = y j :=
    ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
  simp only [hs]
  split
  · rename_i he
    unfold productLaw
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
      ← Finset.prod_erase_mul _ (fun j => v j (y j)) (Finset.mem_univ i)]
    have hprod : ∏ j ∈ Finset.univ.erase i, w j (x j) =
        ∏ j ∈ Finset.univ.erase i, v j (y j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [he j (Finset.mem_erase.mp hj).1, h j (Finset.mem_erase.mp hj).1]
    rw [hprod]
    ring
  · simp

theorem update_balance (w : I → A → ℝ) (x y : I → A) (i : I) :
    productLaw w x * (∑ a, if Function.update x i a = y then w i a else 0) =
    productLaw w y * (∑ a, if Function.update y i a = x then w i a else 0) := by
  exact row_replace_balance w w x y i (fun _ _ => rfl)

/-- `lem:product` Balance for replacement of a parental row. -/
theorem jump_reversible (w : I → A → ℝ) (hw : ∀ i a, 0 ≤ w i a) :
    reversible (productLaw w) (jump w) := by
  refine ⟨fun _ => Finset.prod_nonneg (fun i _ => hw i _),
    fun _ _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => ?_, ?_⟩
  · split <;> first | exact hw _ _ | exact le_rfl
  intro x y
  simp only [jump, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← Finset.mul_sum]
  exact update_balance w x y i

theorem jump_escape (w : I → A → ℝ) (hw : ∀ i a, 0 ≤ w i a)
    (C : (I → A) → Bool) (y : I → A) (hy : C y = false) (hp : ∀ i, 0 < w i (y i)) :
    escape (jump w) C := by
  have hstep (x : I → A) (i : I) :
      0 < jump w x (Function.update x i (y i)) := by
    unfold jump
    apply Finset.sum_pos' (fun j _ => Finset.sum_nonneg (fun a _ =>
      by split <;> first | exact hw _ _ | exact le_rfl))
    refine ⟨i, Finset.mem_univ i, ?_⟩
    apply Finset.sum_pos' (fun a _ => by split <;> first | exact hw _ _ | exact le_rfl)
    exact ⟨y i, Finset.mem_univ _, by simp [hp i]⟩
  intro x
  refine ⟨y, hy, ?_⟩
  let z (J : Finset I) (i : I) := if i ∈ J then y i else x i
  have hx (J : Finset I) :
      Relation.ReflTransGen (fun u v => 0 < jump w u v) x (z J) := by
    induction J using Finset.induction_on with
    | empty =>
      have : z ∅ = x := funext fun i => by simp [z]
      rw [this]
    | @insert i J hi ih =>
      have he : z (insert i J) = Function.update (z J) i (y i) := by
        ext j
        by_cases h : j = i <;> simp [z, h]
      rw [he]
      exact ih.tail (hstep _ _)
  have hfinal : z Finset.univ = y := funext fun i => by simp [z]
  exact hfinal ▸ hx Finset.univ

theorem jump_lap (w : I → A → ℝ) (f : (I → A) → ℝ) (x : I → A) :
    lap (jump w) f x =
      ∑ i, ∑ a, w i a * (f x - f (Function.update x i a)) := by
  unfold lap jump
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [ite_mul]

theorem reset_zero (w : I → A → ℝ) (f : (I → A) → ℝ) (x : I → A) :
    future w f 0 x = f x := by
  have hz (y : I → A) : reset w 0 x y = if x = y then 1 else 0 := by
    by_cases h : x = y
    · simp [h, reset, resetProb]
    · rw [ite_eq_right h]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [resetProb, hi])
  simp [future, hz]

/-- `lem:product` Mass of the transition law along a segment. -/
theorem reset_mass (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1) (t : ℝ) (x : I → A) :
    ∑ y, reset w t x y = 1 := by
  let h (i : I) (a : A) := (if x i = a then Real.exp (-t) else 0) + (1-Real.exp (-t)) * w i a
  have hh (i) : ∑ a, h i a = 1 := by
    simp [h, Finset.sum_add_distrib, ← Finset.mul_sum, hw]
  change ∑ y : I → A, ∏ i, h i (y i) = _
  rw [← Fintype.prod_sum h]
  simp [hh]

omit [Fintype A] [DecidableEq I] in
/-- `lem:product` Detailed balance of the full transition law. -/
theorem reset_reversible (w : I → A → ℝ) (hw : ∀ i a, 0 ≤ w i a) (t : ℝ) (ht : 0 ≤ t) :
    reversible (productLaw w) (reset w t) := by
  refine ⟨fun _ => Finset.prod_nonneg (fun i _ => hw i _), ?_, ?_⟩
  · intro x y
    have hle := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
    refine Finset.prod_nonneg fun i _ =>
      add_nonneg ?_ (mul_nonneg (sub_nonneg.mpr hle) (hw _ _))
    split <;> first | exact (Real.exp_pos _).le | exact le_rfl
  intro x y
  unfold productLaw reset
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases he : x i = y i
  · simp [resetProb, he]
  · simp only [resetProb, ite_eq_right he, ite_eq_right (Ne.symm he)]
    ring

end SweepTracts

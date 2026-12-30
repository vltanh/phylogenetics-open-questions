module

public import SweepTracts.RowPairs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

theorem joint_expand (w : I → A → ℝ) (d : ℝ) (f : (I → A) → (I → A) → ℝ) :
    jointMean w d f =
      ∑ x, ∑ y, productLaw w x * reset w d x y * f x y := by
  simp [jointMean, mean, future, mul_assoc, ← Finset.mul_sum]

theorem joint_mono (w : I → A → ℝ) (d : ℝ) (hw : ∀ i a, 0 ≤ w i a) (hd : 0 ≤ d)
    (f g : (I → A) → (I → A) → ℝ) (h : ∀ x y, f x y ≤ g x y) :
    jointMean w d f ≤ jointMean w d g := by
  have hr := reset_reversible w hw d hd
  rw [joint_expand, joint_expand]
  exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (h x y) (mul_nonneg (hr.1 x) (hr.2.1 x y))

private theorem accidental (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (d : ℝ) (i k : I) (hik : i ≠ k)
    (hi : ∀ a, w i a = uniformCell A) (hk : ∀ a, w k a = uniformCell A) :
    jointMean w d (fun x y => if x i = y k then 1 else 0) = uniformCell A := by
  have he (x : I → A) :
      future w (fun y => if x i = y k then 1 else 0) d x =
      together i k x * Real.exp (-d) + (1-Real.exp (-d)) * uniformCell A := by
    change mean (productLaw (retained w d x)) (fun y => if x i = y k then 1 else 0) = _
    rw [marginal _ (retained_total w hw d x) k (fun a => if x i = a then 1 else 0)]
    simp [mul_ite, retained, together, hk, eq_comm]
  have hp := pair_mean w hw i k hik hi
  unfold jointMean
  simp_rw [he]
  unfold mean at *
  simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul,
    hp, product_mass w hw]
  ring

private theorem same_rows (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (d : ℝ) (i j : I) (hij : i ≠ j)
    (hi : ∀ a, w i a = uniformCell A) (hj : ∀ a, w j a = uniformCell A) :
    jointMean w d (edgeHit i j i j) =
      (Real.exp (-d) + (1-Real.exp (-d)) * uniformCell A)^2 := by
  have he (x : I → A) : future w (edgeHit i j i j x) d x =
      (Real.exp (-d) + (1-Real.exp (-d)) * uniformCell A)^2 := by
    let u := retained w d x
    change mean (productLaw u) (fun y => if x i = y i ∧ x j = y j then 1 else 0) = _
    rw [marginal_pair u (retained_total w hw d x) i j hij
      (fun a b => if x i = a ∧ x j = b then 1 else 0)]
    have hu (b) : ∑ a, u i a * (if x i = a ∧ x j = b then (1:ℝ) else 0) =
        if x j = b then u i (x i) else 0 := by
      by_cases h : x j = b <;> simp [h, mul_ite]
    simp_rw [hu]
    simp [mul_ite, u, retained, hi, hj, sq]
  simp_rw [jointMean, he, mean, ← Finset.sum_mul, product_mass w hw, one_mul]

private theorem paired_rows (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (hw₀ : ∀ i a, 0 ≤ w i a) (d : ℝ) (hd : 0 ≤ d)
    (i j k l : I) (hij : i ≠ j)
    (hi : ∀ a, w i a = uniformCell A) (hj : ∀ a, w j a = uniformCell A)
    (hk : ∀ a, w k a = uniformCell A) (hl : ∀ a, w l a = uniformCell A) :
    jointMean w d (edgeHit i j k l) ≤
      (if i = k ∧ j = l then Real.exp (-d)^2 else 0) + uniformCell A := by
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    rw [same_rows w hw d i j hij hi hj]
    have ht := (Real.exp_pos (-d)).le
    have ht' := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd)
    have hp : 0 ≤ uniformCell A := by unfold uniformCell; positivity
    have hq : uniformCell A ≤ 1 := by
      unfold uniformCell
      by_cases h : Fintype.card A = 0
      · simp [h]
      · have hN : (1:ℝ) ≤ Fintype.card A := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
        exact div_le_self zero_le_one hN
    have hz := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hp hq) (sq_nonneg (1-Real.exp (-d)))
    nlinarith only [hz, mul_nonneg (sq_nonneg (Real.exp (-d))) hp]
  · rename_i h
    rw [zero_add]
    rcases not_and_or.mp h with h | h
    · rw [← accidental w hw d i k h hi hk]
      apply joint_mono _ _ hw₀ hd
      intro x y
      by_cases a : x i = y k <;> simp [edgeHit, a]
      split <;> norm_num
    · rw [← accidental w hw d j l h hj hl]
      apply joint_mono _ _ hw₀ hd
      intro x y
      by_cases a : x j = y l <;> simp [edgeHit, a]
      split <;> norm_num

/-- `lem:rows` Chance of matching a pair of parental labels. -/
theorem edge_overlap (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (hw₀ : ∀ i a, 0 ≤ w i a) (d : ℝ) (hd : 0 ≤ d)
    (i j k l : I) (hij : i ≠ j)
    (hi : ∀ a, w i a = uniformCell A) (hj : ∀ a, w j a = uniformCell A)
    (hk : ∀ a, w k a = uniformCell A) (hl : ∀ a, w l a = uniformCell A) :
    jointMean w d (agreement i j k l) ≤
      (if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then Real.exp (-d)^2 else 0) +
       2 * uniformCell A := by
  have hle : jointMean w d (agreement i j k l) ≤
      jointMean w d (edgeHit i j k l) + jointMean w d (edgeHit i j l k) := by
    have he := joint_mono w d hw₀ hd (agreement i j k l)
      (fun x y => edgeHit i j k l x y + edgeHit i j l k x y) (by
        intro x y
        unfold edgeHit agreement
        split_ifs <;> grind)
    simp only [joint_expand, mul_add, Finset.sum_add_distrib] at he ⊢
    exact he
  refine hle.trans ((add_le_add (paired_rows w hw hw₀ d hd i j k l hij hi hj hk hl)
      (paired_rows w hw hw₀ d hd i j l k hij hi hj hl hk)).trans ?_)
  split_ifs <;> grind

end SweepTracts

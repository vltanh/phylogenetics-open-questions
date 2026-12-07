module

public import IndelColumns.Model

public section

open scoped BigOperators Matrix
open Matrix

namespace IndelColumnsVerified
open IndelColumns

variable {S A O : Type*} [Fintype S] [DecidableEq S]
  [Fintype A] [DecidableEq A] [Fintype O] [DecidableEq O]

theorem adjacent_deletion_joint (g l : ℝ) :
    g * maskStep g l true true = g^2 + l * g * (1 - g) := by
  unfold maskStep maskStationary
  simp only [ite_true]
  ring

theorem stationarity_mask (g l : ℝ) (y : Bool) :
    ∑ x, maskStationary g x * maskStep g l x y = maskStationary g y := by
  cases y <;> simp [maskStep, maskStationary] <;> ring

private theorem mask_row_sum (g l : ℝ) (x : Bool) : ∑ y, maskStep g l x y = 1 := by
  cases x <;> simp [maskStep, maskStationary] <;> ring

private theorem mask_stationary_nonneg {g : ℝ} (hg : 0 ≤ g ∧ g ≤ 1) (x : Bool) :
    0 ≤ maskStationary g x := by
  cases x <;> simp [maskStationary, hg.1, sub_nonneg.mpr hg.2]

private theorem mask_step_nonneg {g l : ℝ} (hg : 0 ≤ g ∧ g ≤ 1) (hl : 0 ≤ l ∧ l < 1)
    (x y : Bool) : 0 ≤ maskStep g l x y := by
  unfold maskStep
  apply add_nonneg
  · split <;> simp [hl.1]
  · exact mul_nonneg (sub_nonneg.mpr hl.2.le) (mask_stationary_nonneg hg y)

private theorem origin_step_nonneg (r : O) {p : ℝ} {iota : O → ℝ}
    {choices : Matrix O O ℝ} (hp : 0 ≤ p) (hq : originConditions r iota choices)
    (o v : O) : 0 ≤ originStep r p iota choices o v := by
  unfold originStep
  split
  · exact mul_nonneg (sub_nonneg.mpr (hq.1 o).2.le) hp
  · exact mul_nonneg (hq.1 o).1 (hq.2.1 o v)

private theorem origin_row_sum (r : O) (p : ℝ) (iota : O → ℝ)
    (choices : Matrix O O ℝ) (hq : originConditions r iota choices) (o : O) :
    ∑ v, originStep r p iota choices o v = (1 - iota o) * p + iota o := by
  classical
  have step (v : O) : originStep r p iota choices o v =
      (if v = r then (1 - iota o) * p else 0) + iota o * choices o v := by
    by_cases hv : v = r
    · simp [originStep, hv, (hq.2.2 o).1]
    · simp [originStep, hv]
  simp only [step, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ← Finset.mul_sum]
  rcases (hq.2.2 o).2 with h | h <;> simp [h]

omit [DecidableEq A] in
theorem tree_law_good {k : ℕ} (r : O) (p : ℝ) (iota : O → ℝ)
    (choices : Matrix O O ℝ) (g l : Fin k → ℝ)
    (emit : O × Masks k → A → ℝ) (blank : A)
    (hp0 : 0 < p) (hp1 : p < 1) (hq : originConditions r iota choices)
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) (hl : ∀ i, 0 ≤ l i ∧ l i < 1)
    (he : ∀ s a, 0 ≤ emit s a) (hs : ∀ s, (∑ a, emit s a) = 1) :
    Good (treeLaw r p iota choices g l emit blank) := by
  classical
  have stationary_sum : ∑ z : Masks k, stationaryMask g z = 1 := by
    unfold stationaryMask
    rw [← Fintype.prod_sum]
    simp [maskStationary]
  have row (z : Masks k) : ∑ t : Masks k, productMask g l z t = 1 := by
    unfold productMask
    rw [← Fintype.prod_sum]
    simp only [mask_row_sum, Finset.prod_const_one]
  refine ⟨?_, ?_, ?_, he, hs, ?_⟩
  · intro s
    change 0 ≤ if s.1 = r then stationaryMask g s.2 else 0
    split
    · exact Finset.prod_nonneg fun i _ => mask_stationary_nonneg (hg i) _
    · exact le_rfl
  · rw [Fintype.sum_prod_type]
    change (∑ o, ∑ z : Masks k, if o = r then stationaryMask g z else 0) = 1
    simp [Finset.sum_ite_irrel, stationary_sum]
  · intro s t
    exact mul_nonneg (origin_step_nonneg r hp0.le hq s.1 t.1)
      (Finset.prod_nonneg fun i _ => mask_step_nonneg (hg i) (hl i) _ _)
  · intro s
    constructor
    · exact mul_pos (sub_pos.mpr (hq.1 s.1).2) (sub_pos.mpr hp1)
    · rw [Fintype.sum_prod_type]
      change (∑ o, ∑ z : Masks k, originStep r p iota choices s.1 o * productMask g l s.2 z) +
        originStop p iota s.1 = 1
      simp only [← Finset.mul_sum, row, mul_one, origin_row_sum r p iota choices hq, originStop]
      ring

omit [Fintype O] in
theorem root_coin_split (r : O) (p : ℝ) (iota : O → ℝ)
    (choices : Matrix O O ℝ) (o : O) (hiota : iota o < 1) :
    originStep r p iota choices o r / (1 - iota o) = p ∧
    originStop p iota o / (1 - iota o) = 1 - p := by
  have hn : 1 - iota o ≠ 0 := (sub_pos.mpr hiota).ne'
  simp only [originStep, originStop, ite_true]
  constructor <;> field_simp

theorem persistent_dependence {g l : ℝ} (hg0 : 0 < g) (hg1 : g < 1) (hl : 0 < l) :
    g^2 < g * maskStep g l true true := by
  rw [adjacent_deletion_joint]
  linarith [mul_pos (mul_pos hl hg0) (sub_pos.mpr hg1)]

omit [DecidableEq S] in
theorem dimension_from_rank {X : Type*} [Fintype X] [DecidableEq X]
    (left : Matrix X S ℝ) (right : Matrix S X ℝ) (joint : Matrix X X ℝ)
    (factor : left * right = joint) : joint.rank ≤ Fintype.card S := by
  rw [← factor]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

private theorem mask_inv_mul (g l : ℝ) (hl : l ≠ 0) (x y : Bool) :
    ∑ z, maskStep g l x z * maskStep g l⁻¹ z y = if x = y then 1 else 0 := by
  cases x <;> cases y <;> simp [maskStep, maskStationary] <;> field_simp <;> ring

private theorem product_mask_right_inverse {k : ℕ} (g l : Fin k → ℝ) (hl : ∀ i, l i ≠ 0) :
    productMask g l * productMask g (fun i => (l i)⁻¹) = 1 := by
  classical
  ext x y
  rw [Matrix.mul_apply]
  change (∑ z : Masks k, (∏ i, maskStep (g i) (l i) (x i) (z i)) *
    (∏ i, maskStep (g i) (l i)⁻¹ (z i) (y i))) = (1 : Matrix (Masks k) (Masks k) ℝ) x y
  simp only [← Finset.prod_mul_distrib, Matrix.one_apply]
  let f (i : Fin k) (t : Bool) :=
    maskStep (g i) (l i) (x i) t * maskStep (g i) (l i)⁻¹ t (y i)
  change (∑ z : Fin k → Bool, ∏ i, f i (z i)) = _
  rw [← Fintype.prod_sum f]
  have entry (i : Fin k) :
      (∑ t : Bool, f i t) = if x i = y i then 1 else 0 :=
    mask_inv_mul (g i) (l i) (hl i) (x i) (y i)
  simp only [entry]
  by_cases h : x = y
  · subst y
    simp
  · rw [ite_eq_right h]
    have diff : ∃ i, x i ≠ y i := by
      by_contra! same
      exact h (funext same)
    obtain ⟨i, hi⟩ := diff
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

omit [DecidableEq S] in
theorem anchored_dimension {k : ℕ} (p : ℝ) (g l : Fin k → ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (hgl : openMaskParameters g l)
    (left : Matrix (Masks k) S ℝ) (right : Matrix S (Masks k) ℝ)
    (hfact : left * right = anchoredTwo p g l) : 2^k ≤ Fintype.card S := by
  classical
  let w (x : Masks k) := (1 - p) * p^2 * stationaryMask g x
  have hW (x : Masks k) : w x ≠ 0 := by
    apply ne_of_gt
    refine mul_pos (mul_pos (sub_pos.mpr hp1) (pow_pos hp0 _)) (Finset.prod_pos ?_)
    intro i _
    cases x i with
    | false => simp [maskStationary, sub_pos.mpr (hgl i).2.1]
    | true => simp [maskStationary, (hgl i).1]
  have hdiag : (diagonal w : Matrix (Masks k) (Masks k) ℝ) *
      diagonal (fun x => (w x)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    simp [hW]
  have hM : anchoredTwo p g l = (diagonal w : Matrix (Masks k) (Masks k) ℝ) *
      productMask g l := by
    ext x y
    rw [Matrix.diagonal_mul]
    rfl
  have undo : anchoredTwo p g l *
      productMask g (fun i => (l i)⁻¹) = diagonal w := by
    rw [hM, Matrix.mul_assoc, product_mask_right_inverse g l (fun i => (hgl i).2.2.1.ne'), mul_one]
  have lower : Fintype.card (Masks k) ≤ (anchoredTwo p g l).rank := by
    calc
      Fintype.card (Masks k) = (1 : Matrix (Masks k) (Masks k) ℝ).rank := Matrix.rank_one.symm
      _ ≤ (diagonal w : Matrix (Masks k) (Masks k) ℝ).rank := by
        rw [← hdiag]
        exact Matrix.rank_mul_le_left _ _
      _ ≤ (anchoredTwo p g l).rank := by
        rw [← undo]
        exact Matrix.rank_mul_le_left _ _
  have card : Fintype.card (Masks k) = 2^k := by simp [Masks]
  rw [← card]
  exact lower.trans (dimension_from_rank left right _ hfact)

end IndelColumnsVerified

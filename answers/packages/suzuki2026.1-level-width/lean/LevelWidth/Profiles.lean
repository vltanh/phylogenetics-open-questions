module

public import LevelWidth.ProfileDefs

set_option autoImplicit false

@[expose] public section

open LevelWidth

namespace LevelWidthProof

/-- The count cap commutes with joining two nonnegative counts. -/
theorem cap_join (k a b : ℕ) : cap k (cap k a + cap k b) = cap k (a + b) := by
  unfold cap
  omega

/-- The cap commutes with the choice of a larger reachable count. -/
theorem cap_choice (k a b : ℕ) : max (cap k a) (cap k b) = cap k (max a b) := by
  unfold cap
  omega

/-- One round-up after a join multiplies the previous common factor by at most
the bucket ratio, without requiring twice the child height. -/
theorem rounded_join_bound (x y x' y' factor bucket : ℝ) (_xn : 0 ≤ x) (_yn : 0 ≤ y)
    (_largeFactor : 1 ≤ factor) (largeBucket : 1 ≤ bucket)
    (xBound : x ≤ x' ∧ x' ≤ factor * x)
    (yBound : y ≤ y' ∧ y' ≤ factor * y)
    (rounded : ℝ) (roundedBound : x' + y' ≤ rounded ∧ rounded ≤ bucket * (x' + y')) :
    x + y ≤ rounded ∧ rounded ≤ (bucket * factor) * (x + y) := by
  have hn : 0 ≤ bucket := zero_le_one.trans largeBucket
  refine ⟨(add_le_add xBound.1 yBound.1).trans roundedBound.1, roundedBound.2.trans ?_⟩
  have h : x' + y' ≤ factor * (x + y) := by
    rw [mul_add]
    exact add_le_add xBound.2 yBound.2
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h hn

/-- The degree requirements force a route between the original ends. -/
theorem gadget_forces_route {V : Type*} (kept : V → V → Prop) (u p q r v : V)
    (enter : Arc kept u p) (mid : Arc kept p q) (exit : Arc kept r v)
    (hasParent : Arc kept p r ∨ Arc kept q r) :
    GadgetRoute kept u p q r v := by
  rcases hasParent with short | long
  · exact .inl ⟨enter,short,exit⟩
  · exact .inr ⟨enter,mid,long,exit⟩


theorem cap_exact (k : ℕ) (t : CountTerm) :
    t.capped k = cap k t.exactCount ∧ (t.capped k ≤ k ↔ t.exactCount ≤ k) := by
  have h : t.capped k = cap k t.exactCount := by
    induction t with
    | value n => rfl
    | join x y l r => rw [CountTerm.capped, CountTerm.exactCount, l, r, cap_join]
    | choice x y l r => rw [CountTerm.capped, CountTerm.exactCount, l, r, cap_choice]
  refine ⟨h, ?_⟩
  rw [h]
  unfold cap
  omega

theorem rounded_term (r : ℝ → ℝ) (b : ℝ) (hb : 1 ≤ b)
    (rounds : ∀ x, 0 ≤ x → x ≤ r x ∧ r x ≤ b * x) (t : CountTerm)
    (d : ℕ) (height : t.depth ≤ d) :
    (t.exactCount : ℝ) ≤ t.rounded r ∧ t.rounded r ≤ b ^ d * (t.exactCount : ℝ) := by
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  induction t generalizing d with
  | value n =>
    simp only [CountTerm.exactCount, CountTerm.rounded]
    exact ⟨le_rfl, le_mul_of_one_le_left (Nat.cast_nonneg n) (one_le_pow₀ hb)⟩
  | join x y l h =>
    rw [CountTerm.depth] at height
    cases d with
    | zero => omega
    | succ k =>
      have left := l k (by omega)
      have right := h k (by omega)
      have rn := rounds _ (add_nonneg ((Nat.cast_nonneg _).trans left.1)
        ((Nat.cast_nonneg _).trans right.1))
      rw [CountTerm.exactCount, Nat.cast_add, CountTerm.rounded, pow_succ']
      exact rounded_join_bound _ _ _ _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (one_le_pow₀ hb) hb left right _ rn
  | choice x y l h =>
    rw [CountTerm.depth] at height
    cases d with
    | zero => omega
    | succ k =>
      have left := l k (by omega)
      have right := h k (by omega)
      have rn := rounds (max (x.rounded r) (y.rounded r))
        (le_max_of_le_left ((Nat.cast_nonneg _).trans left.1))
      rw [CountTerm.exactCount, Nat.cast_max, CountTerm.rounded, pow_succ', mul_assoc]
      refine ⟨(max_le_max left.1 right.1).trans rn.1,
        rn.2.trans (mul_le_mul_of_nonneg_left ?_ hb0)⟩
      exact max_le (left.2.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (pow_nonneg hb0 _)))
        (right.2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (pow_nonneg hb0 _)))

theorem scale_bound (x eps : ℝ) (d : ℕ) (hx : 0 ≤ x) (he : eps ≤ 1)
    (budget : 2 * d * x ≤ eps) : (1 + x) ^ d ≤ 1 + eps := by
  have aux (n : ℕ) : (1 - n * x) * (1 + x)^n ≤ 1 := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, pow_succ', ← mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_right ?_
        (pow_nonneg (add_nonneg zero_le_one hx) k)) ih
      nlinarith [mul_nonneg (add_nonneg (Nat.cast_nonneg (α := ℝ) k) zero_le_one) (sq_nonneg x)]
  have h : (0:ℝ) ≤ d * x := mul_nonneg (Nat.cast_nonneg _) hx
  have pos : 0 < 1 - d * x := by linarith
  apply le_of_mul_le_mul_left _ pos
  exact (aux d).trans (by nlinarith [mul_nonneg h (sub_nonneg.mpr he)])

theorem selected_bound {I : Type} (t : I → CountTerm) (r : ℝ → ℝ) (b eps : ℝ)
    (hb : 1 ≤ b) (rounds : ∀ x, 0 ≤ x → x ≤ r x ∧ r x ≤ b * x)
    (d : ℕ) (height : ∀ i, (t i).depth ≤ d) (factor : b ^ d ≤ 1 + eps)
    (a : I) (selected : ∀ i, (t a).rounded r ≤ (t i).rounded r) :
    ∀ i, ((t a).exactCount : ℝ) ≤ (1 + eps) * ((t i).exactCount : ℝ) := by
  intro i
  have good := fun j => rounded_term r b hb rounds (t j) d (height j)
  exact (good a).1.trans ((selected i).trans ((good i).2.trans
    (mul_le_mul_of_nonneg_right factor (Nat.cast_nonneg _))))

end LevelWidthProof

module

public import TreeDomination.Defs

@[expose] public section

namespace TreeDomination

open scoped BigOperators

private def hingeTerm (a b t : ℝ) : ℝ := max 0 (|a - b| - t * (a + b))

private theorem hingeTerm_nonneg (a b t : ℝ) : 0 ≤ hingeTerm a b t :=
  le_max_left _ _

private theorem hingeTerm_mul (w a b t : ℝ) (hw : 0 ≤ w) :
    hingeTerm (a * w) (b * w) t = hingeTerm a b t * w := by
  unfold hingeTerm
  rw [show a * w - b * w = (a - b) * w by ring, abs_mul, abs_of_nonneg hw,
    show |a - b| * w - t * (a * w + b * w) = (|a - b| - t * (a + b)) * w by ring]
  simpa only [zero_mul] using (max_mul_of_nonneg (0 : ℝ) (|a - b| - t * (a + b)) hw).symm

private theorem hingeTerm_add (a b c d t : ℝ) :
    hingeTerm (a + c) (b + d) t ≤ hingeTerm a b t + hingeTerm c d t := by
  apply max_le
  · exact add_nonneg (hingeTerm_nonneg ..) (hingeTerm_nonneg ..)
  · calc
      |a + c - (b + d)| - t * (a + c + (b + d)) ≤
          (|a - b| - t * (a + b)) + (|c - d| - t * (c + d)) := by
        rw [show a + c - (b + d) = (a - b) + (c - d) by ring]
        have h := abs_add_le (a - b) (c - d)
        linarith
      _ ≤ _ := add_le_add (le_max_right _ _) (le_max_right _ _)

private theorem hingeTerm_sum {A : Type} (s : Finset A) (a b : A → ℝ) (t : ℝ) :
    hingeTerm (∑ x ∈ s, a x) (∑ x ∈ s, b x) t ≤ ∑ x ∈ s, hingeTerm (a x) (b x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hingeTerm]
  | insert x s hx hi =>
    simp only [Finset.sum_insert hx]
    exact (hingeTerm_add ..).trans (add_le_add le_rfl hi)

/-- A stochastic garbling cannot increase any posterior hinge. -/
theorem blackwell_hinge_monotone {A B : Type} [Fintype A] [Fintype B]
    {p : Bool → A → ℝ} {q : Bool → B → ℝ}
    (h : Blackwell p q) (t : ℝ) : hinge q t ≤ hinge p t := by
  obtain ⟨K,hK,hRow,hMaps⟩ := h
  change (∑ b, hingeTerm (q true b) (q false b) t) / 2 ≤
    (∑ a, hingeTerm (p true a) (p false a) t) / 2
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    ∑ b, hingeTerm (q true b) (q false b) t ≤
        ∑ b, ∑ a, hingeTerm (p true a * K a b) (p false a * K a b) t := by
      apply Finset.sum_le_sum
      intro b _
      rw [← hMaps true b,← hMaps false b]
      exact hingeTerm_sum _ _ _ _
    _ = ∑ a, hingeTerm (p true a) (p false a) t := by
      simp_rw [hingeTerm_mul _ _ _ _ (hK _ _)]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.mul_sum,hRow,mul_one]

/-- The moment comparison for no hits on the two height-two path configurations. -/
theorem no_hit_moment_bound {A : Type} [Fintype A] (w z : A → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hz : ∀ a, 0 ≤ z a) :
    (∑ a, w a * z a ^ 2) ^ 2 ≤ (∑ a, w a * z a) * (∑ a, w a * z a ^ 3) := by
  let a : A → ℝ := fun x => Real.sqrt (w x * z x)
  let b : A → ℝ := fun x => a x * z x
  have ha (x : A) : a x ^ 2 = w x * z x := Real.sq_sqrt (mul_nonneg (hw x) (hz x))
  have hb (x : A) : b x ^ 2 = w x * z x ^ 3 := by
    dsimp only [b]
    rw [mul_pow,ha]
    ring
  have hab (x : A) : a x * b x = w x * z x ^ 2 := by
    dsimp only [b]
    rw [← mul_assoc,← pow_two,ha]
    ring
  simpa only [ha,hb,hab] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b

end TreeDomination

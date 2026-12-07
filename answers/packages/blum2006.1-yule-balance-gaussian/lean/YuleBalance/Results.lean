module

public import YuleBalance.Model

public section

namespace YuleBalance

open MeasureTheory
open scoped BigOperators

/-- Every plane tree has positive Yule probability at its own size. -/
theorem positive_tree_probability (t : PlaneTree) : 0 < t.probability := by
  have leavesPos (a : PlaneTree) : 0 < a.leaves := by
    induction a with
    | leaf => decide
    | fork a b ia ib => exact Nat.add_pos_left ia _
  induction t with
  | leaf => norm_num [PlaneTree.probability]
  | fork a b ia ib =>
    have h : 1 < a.leaves + b.leaves := by have := leavesPos a; have := leavesPos b; omega
    apply div_pos (mul_pos ia ib)
    exact sub_pos.mpr (by exact_mod_cast h)

private theorem fork_toll_eq (v : Fin 5) (a b x y : PlaneTree)
    (ha : a.leaves = x.leaves) (hb : b.leaves = y.leaves)
    (hA : a.height = x.height) (hB : b.height = y.height) :
    tolls v (.fork a b) = tolls v (.fork x y) := by
  fin_cases v <;> simp [tolls, bOneToll, PlaneTree.height, ha, hb, hA, hB]

/-- Replacing an equal-size, equal-height fringe preserves every score outside it. -/
theorem fringe_replacement (c : Context) (a b : PlaneTree)
    (leaves : a.leaves = b.leaves) (height : a.height = b.height) :
    (c.fill a).leaves = (c.fill b).leaves ∧ (c.fill a).height = (c.fill b).height ∧
    ∀ j, (c.fill a).addToll (tolls j) - (c.fill b).addToll (tolls j) =
      a.addToll (tolls j) - b.addToll (tolls j) := by
  induction c with
  | hole => exact ⟨leaves, height, fun _ => rfl⟩
  | left c r ih =>
    refine ⟨by simp [Context.fill, PlaneTree.leaves, ih.1],
      by simp [Context.fill, PlaneTree.height, ih.2.1], ?_⟩
    intro j
    simp only [Context.fill, PlaneTree.addToll]
    rw [fork_toll_eq j (c.fill a) r (c.fill b) r ih.1 rfl ih.2.1 rfl]
    linarith only [ih.2.2 j]
  | right l c ih =>
    refine ⟨by simp [Context.fill, PlaneTree.leaves, ih.1],
      by simp [Context.fill, PlaneTree.height, ih.2.1], ?_⟩
    intro j
    simp only [Context.fill, PlaneTree.addToll]
    rw [fork_toll_eq j l (c.fill a) l (c.fill b) rfl ih.1 rfl ih.2.1]
    linarith only [ih.2.2 j]

/-- The manuscript's witnesses have one leaf count and one height. -/
theorem replacement_sizes (i : Fin 6) :
    (replacements i).leaves = 8 ∧ (replacements i).height = 5 := by
  fin_cases i <;> decide

/-- The displayed values are the additive scores of the actual trees. -/
theorem replacement_scores (i : Fin 6) (j : Fin 5) :
    (replacements i).addToll (tolls j) = replacementScores i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [replacements, replacementScores, tolls, PlaneTree.addToll, PlaneTree.leaves,
      PlaneTree.height, bOneToll, ordinaryToll, primeToll, primeFactor, eligibleToll, weightedToll]

/-- The witness score differences detect every nonzero linear combination. -/
theorem replacement_span (u : Fin 5 → ℝ)
    (constant : ∀ i : Fin 6, ∑ j, u j * (replacements i).addToll (tolls j) =
      ∑ j, u j * (replacements 0).addToll (tolls j)) : u = 0 := by
  simp only [replacement_scores] at constant
  have one := constant 1
  have two := constant 2
  have three := constant 3
  have four := constant 4
  have five := constant 5
  norm_num [replacementScores, Fin.sum_univ_succ] at one two three four five
  funext j
  fin_cases j
  · change u 0 = 0
    linarith only [one, two, three, four, five]
  · change u 1 = 0
    linarith only [one, two, three, four, five]
  · change u 2 = 0
    linarith only [one, two, three, four, five]
  · change u 3 = 0
    linarith only [one, two, three, four, five]
  · change u 4 = 0
    linarith only [one, two, three, four, five]

private theorem split_prefix (u t : ℕ → ℝ) (uZero : u 0 = 0) (uOne : u 1 = 0)
    (tOne : t 1 = 0)
    (recurrence : ∀ n : ℕ, 2 ≤ n →
      u n = t n + 2 * (∑ i ∈ Finset.range n, u i) / ((n : ℝ) - 1))
    (n : ℕ) :
    (∑ i ∈ Finset.range n, u i) =
      (n : ℝ) * ((n : ℝ) - 1) * ∑ i ∈ Finset.range n, t i / ((i : ℝ) * (i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n with _ | _ | k
    · simp [uZero]
    · norm_num [Finset.sum_range_succ, uZero, uOne, tOne]
    · have hn : (1 : ℝ) < (k + 2 : ℕ) := by exact_mod_cast Nat.succ_lt_succ (Nat.zero_lt_succ k)
      rw [Finset.sum_range_succ (f := u) (k + 2),
        Finset.sum_range_succ (f := fun i => t i / ((i : ℝ) * (i + 1))) (k + 2),
        recurrence (k + 2) (by omega), ih]
      have subNonzero : ((k + 2 : ℕ) : ℝ) - 1 ≠ 0 := (sub_pos.mpr hn).ne'
      have sizeNonzero : ((k + 2 : ℕ) : ℝ) ≠ 0 := (lt_trans zero_lt_one hn).ne'
      have nextNonzero : ((k + 2 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      field_simp [subNonzero, sizeNonzero, nextNonzero]
      push_cast
      ring

/-- The uniform-split recurrence has the finite weighted-toll solution. -/
theorem split_recurrence (u t : ℕ → ℝ) (uZero : u 0 = 0) (uOne : u 1 = 0)
    (tOne : t 1 = 0)
    (recurrence : ∀ n : ℕ, 2 ≤ n →
      u n = t n + 2 * (∑ i ∈ Finset.range n, u i) / ((n : ℝ) - 1)) (n : ℕ) (hn : 1 ≤ n) :
    u n = t n + 2 * (n : ℝ) * ∑ i ∈ Finset.range n, t i / ((i : ℝ) * (i + 1)) := by
  rcases n with _ | _ | k
  · omega
  · simp [uOne, tOne]
  · have h : (1 : ℝ) < (k + 2 : ℕ) := by exact_mod_cast Nat.succ_lt_succ (Nat.zero_lt_succ k)
    rw [recurrence (k + 2) (by omega), split_prefix u t uZero uOne tOne recurrence]
    field_simp [(sub_pos.mpr h).ne']

/-- The limiting coefficient in the third-order contraction is four fifths. -/
theorem split_contraction_integral :
    (∫ x in (0 : ℝ)..1, x ^ (3 / 2 : ℝ) + (1 - x) ^ (3 / 2 : ℝ)) = 4 / 5 := by
  have integral₁ : IntervalIntegrable (fun x : ℝ => x ^ (3 / 2 : ℝ))
      MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    exact Real.continuous_rpow_const (by norm_num)
  have integral₂ : IntervalIntegrable (fun x : ℝ => (1 - x) ^ (3 / 2 : ℝ))
      MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    exact (Real.continuous_rpow_const (by norm_num : 0 ≤ (3 / 2 : ℝ))).comp
      (continuous_const.sub continuous_id)
  rw [intervalIntegral.integral_add integral₁ integral₂]
  have reflected := intervalIntegral.integral_comp_sub_left
    (a := (0 : ℝ)) (b := 1) (fun x : ℝ => x ^ (3 / 2 : ℝ)) 1
  rw [show (1 : ℝ) - 1 = 0 by norm_num, sub_zero] at reflected
  rw [reflected, integral_rpow (Or.inl (by norm_num))]
  norm_num [Real.zero_rpow]

/-- The transpose of the four-rate derivative is injective. -/
theorem rate_derivative_full_rank (m : ℝ) (u : Fin 4 → ℝ)
    (zero : (![u 0, 2 * u 1, 2 * u 2 + 2 * u 3, -4 * m * u 1 - u 2, -u 3] :
      Fin 5 → ℝ) = 0) : u = 0 := by
  have e₀ := congrFun zero (0 : Fin 5)
  have e₁ := congrFun zero (1 : Fin 5)
  have e₂ := congrFun zero (2 : Fin 5)
  have e₄ := congrFun zero (4 : Fin 5)
  change u 0 = 0 at e₀
  change 2 * u 1 = 0 at e₁
  change 2 * u 2 + 2 * u 3 = 0 at e₂
  change -(u 3) = 0 at e₄
  funext j
  fin_cases j
  · exact e₀
  · change u 1 = 0
    linarith only [e₁]
  · change u 2 = 0
    linarith only [e₂, e₄]
  · change u 3 = 0
    linarith only [e₄]

end YuleBalance

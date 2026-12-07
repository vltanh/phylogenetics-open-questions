module

public import QuartetSampling.Defs

public section

open scoped BigOperators

namespace QuartetSampling

theorem jc_row_sum (length : ℝ) (x : State) : ∑ y : State, jc length x y = 1 := by
  sorry

theorem jc_stationary (length : ℝ) (y : State) :
    ∑ x : State, (1 / 4 : ℝ) * jc length x y = 1 / 4 := by
  sorry

theorem jc_compose (a b : ℝ) (x z : State) :
    ∑ y : State, jc a x y * jc b y z = jc (a+b) x z := by
  sorry

theorem independent_shape_success {k : ℕ} (μ : Alignment k → ℝ) (hμ : ∑ A, μ A = 1)
    (rule : Rule k) (valid : IsRule rule) :
    (∑ q : Shape, ∑ A, μ A * rule A q) / 3 = 1 / 3 := by
  sorry

theorem polya_uniform_step (m : Arm → ℕ) (positive : ∀ i, 0 < m i)
    (h : 5 < ∑ i, m i) :
    (∑ i, ((m i - 1 : ℕ) : ℝ) / (((∑ i, m i) - 1 : ℕ) : ℝ)) /
        ((((∑ i, m i) - 2).choose 4 : ℕ) : ℝ) =
      1 / ((((∑ i, m i) - 1).choose 4 : ℕ) : ℝ) := by
  sorry

theorem inserted_arm_count (es : List Edge) (e : ℕ) (old : Edge)
    (found : es[e]? = some old) (a : Arm) :
    ((insertLeaf es e).filter fun edge => edge.arm == some a).length =
      (es.filter fun edge => edge.arm == some a).length + if old.arm = some a then 1 else 0 := by
  sorry

theorem jc_prune_inserted_tip (a b pendant : ℝ) (x y : State) :
    ∑ u : State, ∑ z : State, jc a x u * jc b u y * jc pendant u z = jc (a+b) x y := by
  sorry

theorem pendant_remainder (x : Fin 4 → ℝ) (r : ℝ) (hr : 0 ≤ r) (hle : r ≤ 1)
    (h : ∀ j, |x j| ≤ 3*r) :
    |(∏ j, (1+x j)) - 1 - ∑ j, x j| ≤ 243*r^2 := by
  sorry

theorem total_rising_moments (r q : ℕ) :
    (∑ s : Fin (2 * r + 6), totalMass r s.val * rising s.val q) =
      rising 5 q * ∏ i : Fin r, (1 + (q : ℝ) / (2 * i.val + 5 : ℕ)) := by
  sorry

theorem total_probability_mass (r : ℕ) :
    ∑ s : Fin (2*r+6), totalMass r s.val = 1 := by
  sorry

theorem four_point_is_rule (k : ℕ) : IsRule (fourPoint (k := k)) := by
  sorry

end QuartetSampling

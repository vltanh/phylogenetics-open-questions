import OneHotPruning.Core

namespace OneHotPruning

/-- The pairwise affine score, including incomplete prefixes and leading/trailing gaps. -/
theorem pair_identity (u v δ : ℚ) (a b : ℕ) :
    pairCost u v δ a b = pairBase u v δ a b -
      δ * ((if b ≤ a then 1 else 0) + (if a ≤ b then 1 else 0)) := by
  unfold pairCost pairBase active dormant
  split_ifs <;> first | omega | ring

variable {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq M] [DecidableEq N]

theorem signature_covers (a : M → ℕ) (b : N → ℕ) : covers (timeSignature a b) := by
  intro p
  simp only [timeSignature, Finset.mem_filter, Finset.mem_univ, true_and]
  exact le_total (b p.2) (a p.1)

theorem loCount_time (a : M → ℕ) (b : N → ℕ) :
    loCount (timeSignature a b) = ∑ p : M × N, if b p.2 ≤ a p.1 then (1 : ℚ) else 0 := by
  classical
  simp [loCount, timeSignature, Finset.sum_boole]

theorem hiCount_time (a : M → ℕ) (b : N → ℕ) :
    hiCount (timeSignature a b) = ∑ p : M × N, if a p.1 ≤ b p.2 then (1 : ℚ) else 0 := by
  classical
  simp [hiCount, timeSignature, Finset.sum_boole]

/-- The actual one-hot SP score has precisely the form used by the no-pruning theorem. -/
theorem cross_cost_identity (u v δ : ℚ) (a : M → ℕ) (b : N → ℕ) :
    crossCost u v δ a b = dScore (nodeBase u v δ a b) δ (timeSignature a b) := by
  classical
  simp only [crossCost, dScore, nodeBase, loCount_time, hiCount_time]
  simp_rw [pair_identity]
  simp only [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_add_distrib]

/-- The common constant depends only on which rows have been consumed, hence only on the cell. -/
theorem nodeBase_same_cell (u v δ : ℚ) (a a' : M → ℕ) (b b' : N → ℕ)
    (ha : ∀ m, a m = 0 ↔ a' m = 0) (hb : ∀ n, b n = 0 ↔ b' n = 0) :
    nodeBase u v δ a b = nodeBase u v δ a' b' := by
  apply Finset.sum_congr rfl
  intro p _
  simp only [pairBase, active, dormant, ha p.1, hb p.2]

/-- At a complete one-hot cell the constant is independent of every timing choice. -/
theorem nodeBase_complete (u v δ : ℚ) (a : M → ℕ) (b : N → ℕ)
    (ha : ∀ m, a m ≠ 0) (hb : ∀ n, b n ≠ 0) :
    nodeBase u v δ a b =
      (2 * (u + v) + δ) * (Fintype.card M * Fintype.card N : ℕ) := by
  classical
  simp [nodeBase, pairBase, active, dormant, ha, hb, Fintype.card_prod] <;> ring

/-- Numerical constants used by the explicit fixed-score family. -/
theorem fixed_scores : 0 < (1 : ℚ) ∧ (1 : ℚ) < 2 ∧
    2 * ((1 : ℚ) + 2) - 1 = 5 := by norm_num

end OneHotPruning

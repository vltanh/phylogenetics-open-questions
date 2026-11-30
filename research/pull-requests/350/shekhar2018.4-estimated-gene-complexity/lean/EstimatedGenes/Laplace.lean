import EstimatedGenes.Defs

namespace EstimatedGenes

open Finset

/-- Finite geometric identity used in the countable-integral bound of Lemma 5. -/
theorem weighted_geometric_identity (N : ℕ) :
    (25 / 64 : ℝ) * (∑ j ∈ range N, ((j : ℝ) + 1) * (3 / 8 : ℝ) ^ j) =
      1 - ((N : ℝ) + 1) * (3 / 8 : ℝ) ^ N +
      (N : ℝ) * (3 / 8 : ℝ) ^ (N + 1) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
      rw [sum_range_succ]
      simp only [Nat.cast_add, Nat.cast_one, pow_succ] at ih ⊢
      nlinarith

theorem weighted_geometric_bound (N : ℕ) :
    (∑ j ∈ range N, ((j : ℝ) + 1) * (3 / 8 : ℝ) ^ j) ≤ (64 / 25 : ℝ) := by
  have hi := weighted_geometric_identity N
  rw [pow_succ] at hi
  have ht : 0 ≤ (1 + (5 / 8 : ℝ) * N) * (3 / 8 : ℝ) ^ N := by positivity
  nlinarith

theorem gaussian_integer_bound (j : ℕ) :
    Real.exp (-((j : ℝ) ^ 2)) ≤ (3 / 8 : ℝ) ^ j := by
  have hsq : (j : ℝ) ≤ (j : ℝ) ^ 2 := by
    exact_mod_cast (show j ≤ j ^ 2 by simpa [pow_two] using Nat.le_mul_self j)
  have hstep : Real.exp (-((j : ℝ) ^ 2)) ≤ Real.exp (-(j : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hid : Real.exp (-(j : ℝ)) = (Real.exp (-1)) ^ j := by
    simpa using Real.exp_mul_natCast (-1) j
  have he : Real.exp (-1) ≤ (3 / 8 : ℝ) := by
    have h := Real.exp_neg_one_lt_d9
    linarith
  rw [hid] at hstep
  exact hstep.trans (by gcongr)

/-- The finite-bin estimate in Lemma 5. The passage from integrals to countably
many bins is an explicitly documented analytic interface; the numerical majorant is proved. -/
theorem finite_laplace_bins (N : ℕ) (mass : ℕ → ℝ) (C α : ℝ)
    (hC : 0 ≤ C) (hα : α ≤ 1)
    (hmass : ∀ j < N, mass j ≤ C * ((j : ℝ) + 1) ^ α) :
    (∑ j ∈ range N, mass j * Real.exp (-((j : ℝ) ^ 2))) ≤ 3 * C := by
  have hterm : ∀ j < N, mass j * Real.exp (-((j : ℝ) ^ 2)) ≤
      C * (((j : ℝ) + 1) * (3 / 8 : ℝ) ^ j) := by
    intro j hj
    have hjnonneg : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    have hp : ((j : ℝ) + 1) ^ α ≤ (j : ℝ) + 1 :=
      Real.rpow_le_self_of_one_le (by linarith) hα
    have hg := gaussian_integer_bound j
    have hupper : 0 ≤ C * ((j : ℝ) + 1) ^ α := by positivity
    calc
      mass j * Real.exp (-((j : ℝ) ^ 2))
          ≤ (C * ((j : ℝ) + 1) ^ α) * (3 / 8 : ℝ) ^ j :=
        mul_le_mul (hmass j hj) hg (Real.exp_pos _).le hupper
      _ ≤ (C * ((j : ℝ) + 1)) * (3 / 8 : ℝ) ^ j := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC) (by positivity)
      _ = C * (((j : ℝ) + 1) * (3 / 8 : ℝ) ^ j) := by ring
  calc
    (∑ j ∈ range N, mass j * Real.exp (-((j : ℝ) ^ 2)))
        ≤ ∑ j ∈ range N, C * (((j : ℝ) + 1) * (3 / 8 : ℝ) ^ j) :=
      Finset.sum_le_sum fun j hj => hterm j (mem_range.mp hj)
    _ = C * (∑ j ∈ range N, ((j : ℝ) + 1) * (3 / 8 : ℝ) ^ j) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ C * (64 / 25 : ℝ) := mul_le_mul_of_nonneg_left (weighted_geometric_bound N) hC
    _ ≤ 3 * C := by nlinarith

end EstimatedGenes

import PatternPruning.Filtration
import PatternPruning.Spectral
import PatternPruning.Pruning

set_option autoImplicit false

namespace PatternPruning

noncomputable section

open scoped BigOperators Matrix

theorem lambda_nonneg (c r : ℝ) (hc : 0 ≤ c) (hr : 0 ≤ r) (k : ℕ) :
    0 ≤ lambda c r k := by
  unfold lambda
  positivity

theorem lambda_pos (c r : ℝ) (hc : 0 ≤ c) (hr : 0 < r) (k : ℕ) (hk : 0 < k) :
    0 < lambda c r k := by
  have hterm : 0 < r * (k : ℝ) := mul_pos hr (Nat.cast_pos.mpr hk)
  have hother : 0 ≤ c * (k.choose 2 : ℝ) := mul_nonneg hc (Nat.cast_nonneg _)
  dsimp [lambda]
  linarith

theorem finite_lambda_injective (n : ℕ) (c r : ℝ) (hc : 0 ≤ c) (hr : 0 < r) :
    Function.Injective (fun k : Fin (n+1) => lambda c r k) := by
  intro i j hij
  apply Fin.ext
  exact (lambda_strictMono c r hc hr).injective hij

/-- This applies the spectral interpolation theorem to the actual six-move
charged-coalescent generator; an annihilator is not a hypothesis. -/
theorem actual_generator_spectral (n : ℕ) (c r : ℝ) (hc : 0 ≤ c) (hr : 0 < r)
    (t : ℝ) :
    Polynomial.aeval (generator n c r)
      (spectralPolynomial n (fun k => lambda c r k) t) =
      NormedSpace.exp (t • generator n c r) := by
  exact spectralPolynomial_evaluates_to_exp (generator n c r) n
    (fun k => lambda c r k) (finite_lambda_injective n c r hc hr)
    (generator_annihilator n c r) t

noncomputable def projector (n : ℕ) (c r : ℝ) (k : Fin (n+1)) :
    Matrix (State n) (State n) ℝ :=
  Polynomial.aeval (generator n c r)
    (Lagrange.basis Finset.univ (fun j : Fin (n+1) => -lambda c r j) k)

theorem actual_edge_spectral (n : ℕ) (c r : ℝ) (hc : 0 ≤ c) (hr : 0 < r)
    (t : ℝ) (v : Vec n) :
    evolve n c r t v =
      ∑ k : Fin (n+1), Real.exp (-lambda c r k * t) •
        (v ᵥ* projector n c r k) := by
  simp only [evolve, Matrix.vecMulLinear_apply]
  rw [matrix_exp_eq_lagrange_sum (generator n c r) n
    (fun k => lambda c r k) (finite_lambda_injective n c r hc hr)
    (generator_annihilator n c r) t, Matrix.vecMul_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact Matrix.vecMul_smul _ _ _

/-- Fuel equal to the count bound is sufficient: every positive transition
strictly lowers the number of nonzero charges. -/
theorem rootMoment_succ_stable (c r : ℝ) (fuel : ℕ) (s : Counts)
    (hs : degree s ≤ fuel) :
    rootMoment c r fuel s = rootMoment c r (fuel+1) s := by
  induction fuel generalizing s with
  | zero =>
      have hz : degree s = 0 := Nat.eq_zero_of_le_zero hs
      simp [rootMoment, hz]
  | succ fuel ih =>
      by_cases hz : degree s = 0
      · simp [rootMoment, hz]
      · conv_lhs => rw [rootMoment, if_neg hz]
        conv_rhs => rw [rootMoment, if_neg hz]
        congr 1
        apply Finset.sum_congr rfl
        intro a _
        by_cases hw : (rawMoves s a).1 = 0
        · simp [hw]
        · rw [ih (rawMoves s a).2 (by
            have hlow := move_lowers s a (Nat.pos_of_ne_zero hw)
            omega)]

theorem rootMoment_recurrence (c r : ℝ) (n : ℕ) (s : Counts)
    (hs : degree s ≤ n) (hpos : 0 < degree s) :
    rootMoment c r n s =
      (∑ a : Fin 6, c * ((rawMoves s a).1 : ℝ) *
        rootMoment c r n (rawMoves s a).2) / lambda c r (degree s) := by
  rw [rootMoment_succ_stable c r n s hs]
  simp only [rootMoment, if_neg (Nat.ne_of_gt hpos)]

end

end PatternPruning

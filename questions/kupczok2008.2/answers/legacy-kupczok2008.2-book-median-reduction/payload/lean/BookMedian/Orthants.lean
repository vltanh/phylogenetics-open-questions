import BookMedian.Cones

noncomputable section
open scoped BigOperators InnerProductSpace

namespace BookMedian
variable {E V : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem pairNorm_mono_norms (x' x : E) (y' y : V)
    (hx : ‖x'‖ ≤ ‖x‖) (hy : ‖y'‖ ≤ ‖y‖) : pairNorm x' y' ≤ pairNorm x y := by
  apply (sq_le_sq₀ (pairNorm_nonneg _ _) (pairNorm_nonneg _ _)).mp
  rw [pairNorm_sq, pairNorm_sq]
  exact add_le_add ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hx)
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hy)

variable {d m I K : Type*} [Fintype d] [Fintype m] [Fintype I] [DecidableEq K]

-- BEGIN ORTHANT DEFINITIONS
/-- Coordinatewise positive-part projection in Euclidean, not sup-norm, coordinates. -/
def positivePart {q : Type*} (x : EuclideanSpace ℝ q) : EuclideanSpace ℝ q :=
  WithLp.toLp 2 (fun i => max (x i) 0)

def InOrthant {q : Type*} (x : EuclideanSpace ℝ q) : Prop := ∀ i, 0 ≤ x i
-- END ORTHANT DEFINITIONS

theorem positivePart_nonneg {q : Type*} (x : EuclideanSpace ℝ q) :
    InOrthant (positivePart x) := fun i => le_max_right (x i) 0

theorem positivePart_distance {q : Type*} [Fintype q]
    (x z : EuclideanSpace ℝ q) (hz : InOrthant z) :
    ‖positivePart x - z‖ ≤ ‖x - z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  change (max (x i) 0 - z i) ^ 2 ≤ (x i - z i) ^ 2
  by_cases hx : 0 ≤ x i
  · rw [max_eq_left hx]
  · rw [max_eq_right (le_of_lt (lt_of_not_ge hx))]
    have hp := mul_nonpos_of_nonpos_of_nonneg (le_of_lt (lt_of_not_ge hx)) (hz i)
    nlinarith [sq_nonneg (x i)]

theorem positivePart_norm {q : Type*} [Fintype q] (x : EuclideanSpace ℝ q) :
    ‖positivePart x‖ ≤ ‖x‖ := by
  simpa using positivePart_distance x 0 (fun _ => le_rfl)

/-- Clipping every common-face and normal coordinate is nonexpansive toward
all observations in positive orthants, including observations on faces. -/
theorem orthant_loss_clipping
    (D : Sample (EuclideanSpace ℝ d) (EuclideanSpace ℝ m) I K)
    (hw : NonnegativeWeights D) (hx : ∀ i, InOrthant (D.spine i))
    (hy : ∀ i, InOrthant (D.normal i)) (j : K)
    (x : EuclideanSpace ℝ d) (y : EuclideanSpace ℝ m) :
    loss D j (positivePart x) (positivePart y) ≤ loss D j x y := by
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i)
  by_cases hij : D.page i = j
  · simp only [distance, hij, ↓reduceIte]
    exact pairNorm_mono_norms _ _ _ _ (positivePart_distance x _ (hx i))
      (positivePart_distance y _ (hy i))
  · simp only [distance, hij, ↓reduceIte]
    apply pairNorm_mono_norms _ _ _ _ (positivePart_distance x _ (hx i))
    simp only [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact add_le_add (positivePart_norm y) le_rfl

theorem orthant_median_transfer
    (D : Sample (EuclideanSpace ℝ d) (EuclideanSpace ℝ m) I K)
    (hw : NonnegativeWeights D) (hx : ∀ i, InOrthant (D.spine i))
    (hy : ∀ i, InOrthant (D.normal i)) (j : K)
    (x : EuclideanSpace ℝ d) (y : EuclideanSpace ℝ m)
    (hm : IsMedian D j x y) :
    InOrthant (positivePart x) ∧ InOrthant (positivePart y) ∧
      IsMedian D j (positivePart x) (positivePart y) := by
  refine ⟨positivePart_nonneg x, positivePart_nonneg y, ?_⟩
  intro k u v
  exact (orthant_loss_clipping D hw hx hy j x y).trans (hm k u v)

end BookMedian
end

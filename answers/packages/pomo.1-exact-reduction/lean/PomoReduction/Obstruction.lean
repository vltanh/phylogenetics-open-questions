import PomoReduction.FullWords

namespace PomoReduction

open Matrix Filter
open scoped Topology

theorem split_witness_determinant (q r : ℕ) (w : State q r → ℝ)
    (P : Matrix (State q r) (State q r) ℝ) :
    (splitWitness q r w P).det =
      (samplingMatrix q r r).det ^ 2 * (∏ z, w z) * P.det := by
  simp only [splitWitness, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_diagonal]
  ring

theorem split_witness_nonsingular (q r : ℕ) (w : State q r → ℝ)
    (P : Matrix (State q r) (State q r) ℝ)
    (hw : ∀ z, w z ≠ 0) (hP : P.det ≠ 0) :
    (splitWitness q r w P).det ≠ 0 := by
  rw [split_witness_determinant]
  exact mul_ne_zero
    (mul_ne_zero (pow_ne_zero 2 (square_sampling_nonsingular q r))
      (Finset.prod_ne_zero_iff.mpr (fun z _ => hw z))) hP

theorem split_witness_rank (q r : ℕ) (w : State q r → ℝ)
    (P : Matrix (State q r) (State q r) ℝ)
    (hw : ∀ z, 0 < w z) (hP : P.det ≠ 0) :
    (splitWitness q r w P).rank = q + r * q.choose 2 := by
  rw [Matrix.rank_of_det_ne_zero
    (split_witness_nonsingular q r w P (fun z => (hw z).ne') hP), card_states]

/-- Any exact hidden-state representation across the split factors through
its state set. The factors are otherwise arbitrary real matrices. -/
theorem no_smaller_factorization (q r d : ℕ) (w : State q r → ℝ)
    (P : Matrix (State q r) (State q r) ℝ)
    (hw : ∀ z, 0 < w z) (hP : P.det ≠ 0)
    (A : Matrix (State q r) (Fin d) ℝ)
    (B : Matrix (Fin d) (State q r) ℝ)
    (hAB : A * B = splitWitness q r w P) : q + r * q.choose 2 ≤ d := by
  calc
    q + r * q.choose 2 = (splitWitness q r w P).rank :=
      (split_witness_rank q r w P hw hP).symm
    _ = (A * B).rank := by rw [hAB]
    _ ≤ A.rank := Matrix.rank_mul_le_left A B
    _ ≤ d := by simpa using A.rank_le_card_width

theorem witness_persists (q r : ℕ) (w : State q r → ℝ)
    (P : Matrix (State q r) (State q r) ℝ)
    (hw : ∀ z, 0 < w z) (hP : P.det ≠ 0)
    (F : ℝ → Matrix (State q r) (State q r) ℝ)
    (hF : ContinuousAt F 0) (hF0 : F 0 = splitWitness q r w P) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (F t).rank = q + r * q.choose 2 := by
  have hdet : (F 0).det ≠ 0 := by
    rw [hF0]
    exact split_witness_nonsingular q r w P (fun z => (hw z).ne') hP
  have hcont : ContinuousAt (fun t => (F t).det) 0 :=
    (continuous_id.matrix_det.continuousAt).comp hF
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), (F t).det ≠ 0 :=
    hcont.eventually_ne hdet
  filter_upwards [he] with t ht
  rw [Matrix.rank_of_det_ne_zero ht, card_states]

end PomoReduction

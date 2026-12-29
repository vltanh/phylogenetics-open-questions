import TkfComposition.Defs

namespace TkfComposition

theorem mean_formula (M a β c p d : ℝ) :
    meanCount M a β c p d = M * β * p + d * (a - M * p) := by
  unfold meanCount numeratorMean slopeOne slopeZero h
  ring

theorem composition_identity (M a β c p d : ℝ) :
    crossLength M a β c p d + h β c * meanCount M a β c p d =
      M * β * c * p := by
  unfold crossLength meanCount numeratorMean slopeOne slopeZero h
  ring

theorem composition_inverse {M β c : ℝ} (hM : 0 < M) (hβ : 0 < β)
    (hc : 0 < c) (a p d : ℝ) :
    recoverComposition M β c (meanCount M a β c p d)
      (crossLength M a β c p d) = p := by
  unfold recoverComposition
  rw [composition_identity]
  have hn : M * β * c ≠ 0 := ne_of_gt (mul_pos (mul_pos hM hβ) hc)
  apply (div_eq_iff hn).2
  ring

theorem contrast_mean_formula (M a β c p d : ℝ) :
    contrastMean M a β c p d = d * (a - M * p) := by
  unfold contrastMean meanLength
  rw [mean_formula]
  ring

theorem contrast_square_formula (M a β c p d : ℝ) :
    contrastSquare M a β c p d =
      d ^ 2 * (a * (1 - p) ^ 2 + (M - a) * p ^ 2) := by
  unfold contrastSquare secondCount crossLength secondLength
    numeratorMean slopeOne slopeZero h
  ring

theorem contrast_quadratic (M a β c p d : ℝ) :
    M * p * (1 - p) * d ^ 2 +
      (1 - 2 * p) * contrastMean M a β c p d * d =
        contrastSquare M a β c p d := by
  rw [contrast_mean_formula, contrast_square_formula]
  ring

theorem count_inverse {d : ℝ} (hd : 0 < d) (M a β c p : ℝ) :
    recoverCount M p (contrastMean M a β c p d) d = a := by
  unfold recoverCount
  rw [contrast_mean_formula]
  field_simp [ne_of_gt hd]
  ring

theorem silent_observable (M β c d : ℝ) :
    observable M 0 β c 0 d = (0, 0, 0) ∧
    observable M M β c 1 d =
      (meanLength M β, secondLength M β c, secondLength M β c) := by
  constructor <;> ext <;>
    dsimp [observable, meanCount, crossLength, secondCount, numeratorMean,
      slopeOne, slopeZero, meanLength, secondLength, h] <;> ring

theorem composition_error (M β c mean cross mean' cross' : ℝ) :
    recoverComposition M β c mean' cross' -
      recoverComposition M β c mean cross =
      ((cross' - cross) + h β c * (mean' - mean)) / (M * β * c) := by
  unfold recoverComposition
  ring

theorem composition_error_bound {M β c : ℝ} (hM : 0 < M) (hβ : 0 < β)
    (hc : 0 < c) (mean cross mean' cross' : ℝ) :
    |recoverComposition M β c mean' cross' -
      recoverComposition M β c mean cross| ≤
      (|cross' - cross| + |h β c| * |mean' - mean|) / (M * β * c) := by
  rw [composition_error, abs_div, abs_of_pos (mul_pos (mul_pos hM hβ) hc)]
  apply div_le_div_of_nonneg_right _ (le_of_lt (mul_pos (mul_pos hM hβ) hc))
  calc
    |cross' - cross + h β c * (mean' - mean)| ≤
      |cross' - cross| + |h β c * (mean' - mean)| := abs_add_le _ _
    _ = |cross' - cross| + |h β c| * |mean' - mean| := by rw [abs_mul]

end TkfComposition

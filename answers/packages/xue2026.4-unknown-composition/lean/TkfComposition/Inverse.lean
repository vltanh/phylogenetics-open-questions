import TkfComposition.Moments

namespace TkfComposition

theorem contrast_nonneg {M a p d β c : ℝ} (ha : 0 ≤ a) (haM : a ≤ M) :
    0 ≤ contrastSquare M a β c p d := by
  rw [contrast_square_formula]
  exact mul_nonneg (sq_nonneg _) (add_nonneg
    (mul_nonneg ha (sq_nonneg _)) (mul_nonneg (sub_nonneg.mpr haM) (sq_nonneg _)))

theorem contrast_pos_interior {M a p d β c : ℝ}
    (hM : 0 < M) (ha : 0 ≤ a) (haM : a ≤ M)
    (hp : 0 < p) (hp1 : p < 1) (hd : 0 < d) :
    0 < contrastSquare M a β c p d := by
  rw [contrast_square_formula]
  apply mul_pos (sq_pos_of_pos hd)
  by_cases haz : a = 0
  · rw [haz]
    simpa using mul_pos hM (sq_pos_of_pos hp)
  · have hap : 0 < a := by
      by_contra hh
      exact haz (le_antisymm (le_of_not_gt hh) ha)
    exact add_pos_of_pos_of_nonneg
      (mul_pos hap (sq_pos_of_pos (sub_pos.mpr hp1)))
      (mul_nonneg (sub_nonneg.mpr haM) (sq_nonneg p))

theorem contrast_zero_iff {M a p d β c : ℝ}
    (hM : 0 < M) (had : admissible M a p d) :
    contrastSquare M a β c p d = 0 ↔ silent M a p := by
  rcases had with ⟨ha, haM, hp, hp1, hd⟩
  by_cases hpz : p = 0
  · rw [contrast_square_formula, hpz]
    have hd2 : d ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hd)
    simp [silent, hpz, hd2]
  by_cases hpo : p = 1
  · rw [contrast_square_formula, hpo]
    have hd2 : d ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hd)
    simp [silent, hpo, hd2, sub_eq_zero, eq_comm]
  · have hpp : 0 < p := by
      by_contra hh
      exact hpz (le_antisymm (le_of_not_gt hh) hp)
    have hpp1 : p < 1 := by
      by_contra hh
      exact hpo (le_antisymm hp1 (le_of_not_gt hh))
    have hi : 0 < contrastSquare M a β c p d :=
      contrast_pos_interior hM ha haM hpp hpp1 hd
    simp [ne_of_gt hi, silent, hpz, hpo]

theorem positive_root_unique {A B S d e : ℝ}
    (hA : 0 ≤ A) (hS : 0 < S) (hd : 0 < d) (he : 0 < e)
    (hdeq : A * d ^ 2 + B * d = S)
    (heeq : A * e ^ 2 + B * e = S) : d = e := by
  have hmul : (A * d * e + S) * (d - e) = 0 := by
    have h1 := congrArg (fun x : ℝ => x * e) hdeq
    have h2 := congrArg (fun x : ℝ => x * d) heeq
    nlinarith [h1, h2]
  have hpos : 0 < A * d * e + S :=
    add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hA (le_of_lt hd))
      (le_of_lt he)) hS
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (ne_of_gt hpos))

theorem positive_root_formula {A B S d : ℝ}
    (hA : 0 < A) (hS : 0 < S) (hd : 0 < d)
    (heq : A * d ^ 2 + B * d = S) : positiveRoot A B S = d := by
  have hlin : 0 < 2 * A * d + B := by
    by_contra hn
    have hn' : 2 * A * d + B ≤ 0 := le_of_not_gt hn
    have hmul := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hd) hn'
    have hpos := mul_pos hA (sq_pos_of_pos hd)
    nlinarith [hmul, hpos]
  have hdisc : B ^ 2 + 4 * A * S = (2 * A * d + B) ^ 2 := by
    nlinarith [heq]
  unfold positiveRoot
  rw [hdisc, Real.sqrt_sq_eq_abs, abs_of_pos hlin]
  field_simp [ne_of_gt hA]
  ring

theorem rate_inverse_interior {M a p d β c : ℝ}
    (hM : 0 < M) (ha : 0 ≤ a) (haM : a ≤ M)
    (hp : 0 < p) (hp1 : p < 1) (hd : 0 < d) :
    positiveRoot (M * p * (1 - p))
      ((1 - 2 * p) * contrastMean M a β c p d)
      (contrastSquare M a β c p d) = d := by
  apply positive_root_formula (mul_pos (mul_pos hM hp) (sub_pos.mpr hp1))
    (contrast_pos_interior hM ha haM hp hp1 hd) hd
  exact contrast_quadratic M a β c p d

theorem rate_inverse_zero {M a d β c : ℝ} (ha : 0 < a) (hd : 0 < d) :
    contrastSquare M a β c 0 d / contrastMean M a β c 0 d = d := by
  rw [contrast_square_formula, contrast_mean_formula]
  field_simp [ne_of_gt ha, ne_of_gt hd]
  ring

theorem rate_inverse_one {M a d β c : ℝ} (haM : a < M) (hd : 0 < d) :
    -contrastSquare M a β c 1 d / contrastMean M a β c 1 d = d := by
  rw [contrast_square_formula, contrast_mean_formula]
  have ham : a - M ≠ 0 := ne_of_lt (sub_neg.mpr haM)
  field_simp [ham, ne_of_gt hd]
  ring

end TkfComposition

import SegmentLDA.Algebra

namespace SegmentLDA
open scoped BigOperators

 theorem linear_split {ι : Type*} [Fintype ι]
    (rows : ι → V3) (coeff : ι → ℝ) (w : V3) :
    (∑ i, coeff i * dot3 (rows i) w) =
      (∑ i, coeff i * rows i 0) * w 0 +
      (∑ i, coeff i * rows i 1) * w 1 +
      (∑ i, coeff i * rows i 2) * w 2 := by
  simp only [dot3, mul_add, ← mul_assoc, Finset.sum_add_distrib,
    ← Finset.sum_mul] <;> ring

 theorem stationarity_of_coordinates {ι κ : Type*} [Fintype ι] [Fintype κ]
    (rows : ι → V3) (guards : κ → V3) (ell x : V3)
    (mu : κ → ℝ) (nu : ℝ)
    (hs : ∀ j, 2 * (∑ i, dot3 (rows i) x * rows i j) =
      (∑ k, mu k * guards k j) + nu * ell j) (h : V3) :
    derivative rows x h = (∑ k, mu k * dot3 (guards k) h) + nu * dot3 ell h := by
  unfold derivative
  rw [linear_split rows (fun i => dot3 (rows i) x) h, linear_split guards mu h]
  have hs0 := hs 0
  have hs1 := hs 1
  have hs2 := hs 2
  simp only [dot3] at hs0 hs1 hs2 ⊢
  linear_combination h 0 * hs0 + h 1 * hs1 + h 2 * hs2

 theorem certificate_minimizes {ι κ : Type*} [Fintype ι] [Fintype κ]
    (rows : ι → V3) (guards : κ → V3) (ell : V3) (s : ℝ)
    (x : V3) (mu : κ → ℝ) (nu : ℝ)
    (cert : Certificate rows guards ell s x mu nu)
    (y : V3) (hy : Cone guards y) (hn : dot3 ell y = s) :
    quadratic rows x ≤ quadratic rows y := by
  have hsum : 0 ≤ ∑ k, mu k * dot3 (guards k) (fun j => y j - x j) := by
    apply Finset.sum_nonneg
    intro k _
    rw [dot3_sub]
    have h1 := mul_nonneg (cert.dual_nonneg k) (hy k)
    have h2 := cert.complementary k
    nlinarith
  have heq : dot3 ell (fun j => y j - x j) = 0 := by
    rw [dot3_sub, hn, cert.normalized]
    ring
  have hd : 0 ≤ derivative rows x (fun j => y j - x j) := by
    rw [cert.stationary, heq, mul_zero, add_zero]
    exact hsum
  have hq := quadratic_nonneg rows (fun j => y j - x j)
  have hexp := quadratic_expansion rows x y
  linarith

 theorem cell_scale_positive (al ah bl bh : ℝ) (w ell : V3)
    (hc : Cell al ah bl bh w) (hn : dot3 ell w ≠ 0) : 0 < w 2 := by
  have hne : w 2 ≠ 0 := by
    intro hz
    have h0 : w 0 = 0 := by
      have h1 := hc.lower_left
      have h2 := hc.upper_left
      rw [hz] at h1 h2
      nlinarith
    have h1 : w 1 = 0 := by
      have h2 := hc.lower_right
      have h3 := hc.upper_right
      rw [hz] at h2 h3
      nlinarith
    apply hn
    simp [dot3, h0, h1, hz]
  exact lt_of_le_of_ne hc.scale_nonneg (Ne.symm hne)

 theorem recover_cell (al ah bl bh : ℝ) (w ell : V3)
    (hc : Cell al ah bl bh w) (hn : dot3 ell w ≠ 0) :
    al ≤ w 0 / w 2 ∧ w 0 / w 2 ≤ ah ∧
    bl ≤ w 1 / w 2 ∧ w 1 / w 2 ≤ bh ∧ w 0 / w 2 ≤ w 1 / w 2 := by
  have hz := cell_scale_positive al ah bl bh w ell hc hn
  refine ⟨(le_div_iff₀ hz).2 hc.lower_left, (div_le_iff₀ hz).2 hc.upper_left,
    (le_div_iff₀ hz).2 hc.lower_right, (div_le_iff₀ hz).2 hc.upper_right, ?_⟩
  exact (div_le_div_iff_of_pos_right hz).2 hc.ordered

/-- The normalized quadratic minimum is a uniform Fisher upper bound.
The statement uses the original positive-scatter ratio domain. -/
 theorem normalized_ratio_bound (C D q t : ℝ) (hD : 0 < D)
    (hnorm : (t * C) ^ 2 = 1) (hmin : q ≤ t ^ 2 * D) (hq : 0 < q) :
    C ^ 2 / D ≤ 1 / q := by
  have hc : C ^ 2 * t ^ 2 = 1 := by nlinarith [hnorm]
  have hmul := mul_le_mul_of_nonneg_right hmin (sq_nonneg C)
  have hbound : q * C ^ 2 ≤ D := by
    calc
      q * C ^ 2 ≤ (t ^ 2 * D) * C ^ 2 := hmul
      _ = (C ^ 2 * t ^ 2) * D := by ring
      _ = D := by rw [hc, one_mul]
  apply (div_le_div_iff₀ hD hq).2
  nlinarith

 theorem positive_normalization (C : ℝ) (hC : 0 < C) : (1 / C) * C = 1 := by
  field_simp [ne_of_gt hC]

 theorem negative_normalization (C : ℝ) (hC : C < 0) : (1 / (-C)) * C = -1 := by
  have hne : C ≠ 0 := ne_of_lt hC
  field_simp [hne]

 theorem perfect_separation_of_normalized_zero (C D t : ℝ)
    (hnorm : (t * C) ^ 2 = 1) (hq : t ^ 2 * D = 0) : D = 0 ∧ C ≠ 0 := by
  have ht : t ≠ 0 := by intro h; simp [h] at hnorm
  have hC : C ≠ 0 := by intro h; simp [h] at hnorm
  exact ⟨(mul_eq_zero.mp hq).resolve_left (pow_ne_zero _ ht), hC⟩

/-- A strict improvement on every observed-endpoint fit in the six-observation
fixture is separated from the general optimization theorem. -/
 theorem interior_endpoint_improvement : (1 : ℝ) / 6 < 4 / 21 := by norm_num

end SegmentLDA

import LilyLongBranch.Prior

namespace LilyLongBranch

noncomputable section

theorem pair_attenuation (r s : ℝ) (x y : Letter) :
    (∑ u : Letter, ∑ v : Letter, jc r x u * jc s y v * pairStatistic u v) =
      r * s * pairStatistic x y := by
  fin_cases x <;> fin_cases y <;>
    norm_num [jc, pairStatistic, Fin.sum_univ_succ] <;> ring

theorem pair_mean_identity {p : Word → ℝ} (hp : ∑ x, p x = 1) (i j : Fin 4) :
    finiteMean p (fun x => pairStatistic (x i) (x j)) =
      4 * (∑ x : Word, if x i = x j then p x else 0) - 1 := by
  have he : ∀ x : Word, p x * pairStatistic (x i) (x j) =
      4 * (if x i = x j then p x else 0) - p x := by
    intro x
    by_cases h : x i = x j <;> simp [pairStatistic, h] <;> ring
  simp_rw [finiteMean, he, Finset.sum_sub_distrib, ← Finset.mul_sum, hp]

private lemma log_quadratic_bound {z : ℝ} (hz : |z| ≤ 1 / 2) :
    |Real.log (1 + z) - z| ≤ 2 * z ^ 2 := by
  have hz' : |-z| < 1 := by rw [abs_neg]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hz' 1
  have hh : |Real.log (1 + z) - z| ≤ z ^ 2 / (1 - |z|) := by
    simpa [Finset.sum_range_succ, abs_neg, sq_abs, sub_eq_add_neg, add_comm] using h
  have hd : 0 < 1 - |z| := by linarith
  apply hh.trans
  apply (div_le_iff₀ hd).2
  nlinarith [sq_nonneg z]

/-- Converts the explicit Fourier error to the log-score error used in the
selection criterion. The generous constant also covers both rooted shapes. -/
theorem log_density_remainder {D t s b : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 32)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 2 * b) (hs : |s| ≤ 3)
    (hD : |D - (1 + t * s)| ≤ 192 * b ^ 2) :
    0 < D ∧ |Real.log D - t * s| ≤ 512 * b ^ 2 := by
  have hs0 : 0 ≤ |s| := abs_nonneg s
  have hts : |t * s| ≤ 6 * b := by
    rw [abs_mul, abs_of_nonneg ht0]
    calc
      _ ≤ (2 * b) * 3 := mul_le_mul ht1 hs hs0 (by positivity)
      _ = _ := by ring
  have hbSquare : 192 * b ^ 2 ≤ 6 * b := by
    nlinarith [mul_le_mul_of_nonneg_left hb1 hb0]
  have hz : |D - 1| ≤ 12 * b := by
    have hh : |D - 1| ≤ |D - (1 + t * s)| + |t * s| := by
      convert abs_add_le (D - (1 + t * s)) (t * s) using 1 <;> ring
    nlinarith
  have hzhalf : |D - 1| ≤ 1 / 2 := by linarith
  have hpos : 0 < D := by
    have h := (abs_le.mp hzhalf).1
    linarith
  refine ⟨hpos, ?_⟩
  have hlog := log_quadratic_bound hzhalf
  have hlog' : |Real.log D - (D - 1)| ≤ 2 * (D - 1) ^ 2 := by
    convert hlog using 1 <;> congr 1 <;> ring
  have hsq : (D - 1) ^ 2 ≤ 144 * b ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg (D - 1)) hz 2
    nlinarith [sq_abs (D - 1)]
  have hh : |Real.log D - t * s| ≤
      |Real.log D - (D - 1)| + |D - (1 + t * s)| := by
    convert abs_add_le (Real.log D - (D - 1)) (D - (1 + t * s)) using 1 <;> ring
  nlinarith [sq_nonneg b]

theorem balanced_density_remainder {D₁ D₂ t s₁ s₂ B : ℝ}
    (h₁ : |D₁ - (1 + t * s₁)| ≤ B)
    (h₂ : |D₂ - (1 + t * s₂)| ≤ B) :
    |(D₁ + D₂) / 2 - (1 + t * ((s₁ + s₂) / 2))| ≤ B := by
  have hh := abs_add_le (D₁ - (1 + t * s₁)) (D₂ - (1 + t * s₂))
  have he : (D₁ + D₂) / 2 - (1 + t * ((s₁ + s₂) / 2)) =
      ((D₁ - (1 + t * s₁)) + (D₂ - (1 + t * s₂))) / 2 := by ring
  rw [he, abs_div]
  norm_num
  linarith

theorem balanced_statistic_bound {s₁ s₂ : ℝ}
    (h₁ : |s₁| ≤ 3) (h₂ : |s₂| ≤ 3) : |(s₁ + s₂) / 2| ≤ 3 := by
  rw [abs_div]
  norm_num
  linarith [abs_add_le s₁ s₂]

theorem finite_mean_error {p f g : Word → ℝ} {B : ℝ}
    (hp : ∀ x, 0 ≤ p x) (hnorm : ∑ x, p x = 1)
    (h : ∀ x, |f x - g x| ≤ B) :
    |finiteMean p f - finiteMean p g| ≤ B := by
  have he : finiteMean p f - finiteMean p g = ∑ x, p x * (f x - g x) := by
    simp [finiteMean, mul_sub, Finset.sum_sub_distrib]
  rw [he]
  calc
    _ ≤ ∑ x, |p x * (f x - g x)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x, p x * |f x - g x| := by
      apply Finset.sum_congr rfl
      intro x _
      rw [abs_mul, abs_of_nonneg (hp x)]
    _ ≤ ∑ x, p x * B := Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (hp x))
    _ = B := by rw [← Finset.sum_mul, hnorm, one_mul]

theorem score_error {p q S : Word → ℝ} {t B : ℝ}
    (hp : ∀ x, 0 ≤ p x) (hnorm : ∑ x, p x = 1)
    (h : ∀ x, |Real.log (256 * q x) - t * S x| ≤ B) :
    |score p q - t * finiteMean p S| ≤ B := by
  have hm : finiteMean p (fun x => t * S x) = t * finiteMean p S := by
    simp only [finiteMean, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [← hm]
  exact finite_mean_error hp hnorm h

/-- All candidate roots on the two unwanted unrooted splits are covered by
the bad-score inequality. One rooted witness suffices on the wanted
split, because the posterior sums positive rooted weights. -/
theorem long_branch_score_gap {a κ b βA e C good bad : ℝ}
    (ha : 0 < a) (hκ : 0 < κ) (hb : 0 < b)
    (hA0 : 0 ≤ βA) (hA : b / 2 ≤ βA) (hAb : βA ≤ b)
    (hC : 0 ≤ C) (he : 0 ≤ e) (heκ : e ≤ κ / 8)
    (hsmall : C * b ≤ 3 * a * κ / 16)
    (hgood : 3 * a * κ * βA - C * βA ^ 2 ≤ good)
    (hbad : bad ≤ 3 * a * e * b + C * b ^ 2) :
    3 * a * κ * b / 4 ≤ good - bad ∧ bad < good := by
  have hsquare : βA ^ 2 ≤ b ^ 2 := by nlinarith
  have hcSquare : C * βA ^ 2 ≤ C * b ^ 2 := mul_le_mul_of_nonneg_left hsquare hC
  have hglinear : 3 * a * κ * (b / 2) ≤ 3 * a * κ * βA :=
    mul_le_mul_of_nonneg_left hA (by positivity)
  have hblinear : 3 * a * e * b ≤ 3 * a * (κ / 8) * b := by
    nlinarith [mul_le_mul_of_nonneg_left heκ (show 0 ≤ 3 * a * b by positivity)]
  have hquad : C * b ^ 2 ≤ 3 * a * κ * b / 16 := by
    nlinarith [mul_le_mul_of_nonneg_right hsmall hb.le]
  constructor
  · nlinarith
  · have hpos : 0 < 3 * a * κ * b / 4 := by positivity
    nlinarith

end
end LilyLongBranch

module
public import RegionalGap.Main
import all RegionalGap.Main
public noncomputable section

namespace RegionalGap

theorem unpaired_total (u v : ℕ) :
    u + v = absDifference u v + 2 * min u v := by
  unfold absDifference
  omega

theorem geometric_factorization (q : ℝ) (u v : ℕ) (hq : 0 ≤ q) :
    geometricMass q u * geometricMass q v =
      differenceMass q (absDifference u v) * geometricMass (q ^ 2) (min u v) := by
  have hden : 1 + q ≠ 0 := by linarith
  unfold geometricMass differenceMass
  calc
    _ = (1 - q) ^ 2 * q ^ (u + v) := by rw [pow_add]; ring
    _ = _ := by
      rw [unpaired_total, pow_add, pow_mul]
      field_simp
      ring

theorem fit_equation (m : ℝ) (hm : 0 ≤ m) :
    0 ≤ rawFit m ∧ rawFit m < 1 ∧ 2 * rawFit m = m * (1 - (rawFit m) ^ 2) := by
  let s := Real.sqrt (1 + m ^ 2)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = 1 + m ^ 2 := Real.sq_sqrt (by positivity)
  have hsmall : m < s := by nlinarith
  have hden : 0 < 1 + s := by positivity
  change 0 ≤ m / (1 + s) ∧ m / (1 + s) < 1 ∧
    2 * (m / (1 + s)) = m * (1 - (m / (1 + s)) ^ 2)
  refine ⟨div_nonneg hm hden.le, (div_lt_one hden).mpr (by linarith), ?_⟩
  have hdiff : (1 + s) ^ 2 - m ^ 2 = 2 * (1 + s) := by nlinarith
  field_simp
  linear_combination -m * hdiff

theorem fit_monotone (lo hi m n : ℝ) (hm : 0 ≤ m) (hmn : m ≤ n) :
    clampedFit lo hi m ≤ clampedFit lo hi n := by
  obtain ⟨hf, hlt, he⟩ := fit_equation m hm
  obtain ⟨hg, _, hz⟩ := fit_equation n (hm.trans hmn)
  have hfit : rawFit m ≤ rawFit n := by
    by_contra! h
    have hbound : 0 ≤ 1 - (rawFit m) ^ 2 := by nlinarith
    have hsq : 1 - (rawFit m) ^ 2 ≤ 1 - (rawFit n) ^ 2 := by nlinarith
    have htwo : 2 * rawFit m ≤ 2 * rawFit n := calc
      _ = m * (1 - (rawFit m) ^ 2) := he
      _ ≤ n * (1 - (rawFit m) ^ 2) := mul_le_mul_of_nonneg_right hmn hbound
      _ ≤ n * (1 - (rawFit n) ^ 2) := mul_le_mul_of_nonneg_left hsq (hm.trans hmn)
      _ = _ := hz.symm
    linarith
  exact min_le_min_left _ (max_le_max_left _ hfit)

theorem optimum_gap_monotone (base₁ base₂ gap₁ gap₂ lambda₁ lambda₂ : ℝ)
    (hSlope : lambda₂ < lambda₁)
    (h₁ : cost base₁ gap₁ lambda₁ ≤ cost base₂ gap₂ lambda₁)
    (h₂ : cost base₂ gap₂ lambda₂ ≤ cost base₁ gap₁ lambda₂) : gap₁ ≤ gap₂ := by
  by_contra h
  have hp := mul_pos (sub_pos.mpr hSlope) (sub_pos.mpr (lt_of_not_ge h))
  unfold cost at h₁ h₂
  nlinarith

theorem conservative_rank_count {n : ℕ} (score : Fin n → ℤ) (k : ℕ) :
    (Finset.univ.filter (fun i => upperRank score i ≤ k)).card ≤ k := by
  classical
  let selected : Finset (Fin n) := Finset.univ.filter (fun i => upperRank score i ≤ k)
  change selected.card ≤ k
  by_cases h : selected.Nonempty
  · let values := selected.image score
    let m := values.min' (h.image score)
    have hm : m ∈ values := Finset.min'_mem _ _
    obtain ⟨i, hi, hscore⟩ := Finset.mem_image.mp hm
    have hirank : upperRank score i ≤ k := (Finset.mem_filter.mp hi).2
    have hsubset : selected ⊆ Finset.univ.filter (fun j => score i ≤ score j) := by
      intro j hj
      have hmin : m ≤ score j := Finset.min'_le _ _ (Finset.mem_image_of_mem score hj)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hscore ▸ hmin⟩
    exact (Finset.card_le_card hsubset).trans hirank
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

end RegionalGap

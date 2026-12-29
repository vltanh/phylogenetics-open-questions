module

public import GDLPooled.Rates

@[expose] public section

namespace GDLPooled

theorem rateDenominator_ne_zero {birth death t : ℝ}
    (hb : 0 ≤ birth) (hd : 0 ≤ death) (ht : 0 ≤ t) (hne : birth ≠ death) :
    birth - death * Real.exp (-(birth - death) * t) ≠ 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have he : 1 ≤ Real.exp (-(birth - death) * t) := by
      exact Real.one_le_exp_iff.mpr (by nlinarith)
    have hx : birth - death * Real.exp (-(birth - death) * t) < 0 := by nlinarith
    exact ne_of_lt hx
  · have he : Real.exp (-(birth - death) * t) ≤ 1 := by
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    have hx : 0 < birth - death * Real.exp (-(birth - death) * t) := by nlinarith
    exact ne_of_gt hx

theorem count_parameters_valid {birth death t : ℝ}
    (hb : 0 ≤ birth) (hd : 0 ≤ death) (ht : 0 ≤ t) :
    0 ≤ extinctionProb birth death t ∧ extinctionProb birth death t < 1 ∧
    0 ≤ geometricRatio birth death t ∧ geometricRatio birth death t < 1 := by
  by_cases hne : birth = death
  · have hp : 0 < 1 + birth * t := by positivity
    have hn : 0 ≤ birth * t := mul_nonneg hb ht
    have h0 : 0 ≤ birth * t / (1 + birth * t) := div_nonneg hn (le_of_lt hp)
    have h1 : birth * t / (1 + birth * t) < 1 := (div_lt_one hp).mpr (by linarith)
    simp only [extinctionProb, geometricRatio, if_pos hne]
    exact ⟨h0, h1, h0, h1⟩
  · simp only [extinctionProb, geometricRatio, if_neg hne]
    have hex := Real.exp_pos (-(birth - death) * t)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have he : 1 ≤ Real.exp (-(birth - death) * t) :=
        Real.one_le_exp_iff.mpr (by nlinarith)
      have hden : birth - death * Real.exp (-(birth - death) * t) < 0 := by nlinarith
      have he' : 1 - Real.exp (-(birth - death) * t) ≤ 0 := by linarith
      have hp0 : 0 ≤ death * (1 - Real.exp (-(birth - death) * t)) /
          (birth - death * Real.exp (-(birth - death) * t)) :=
        (le_div_iff_of_neg hden).mpr (by nlinarith)
      have hq0 : 0 ≤ birth * (1 - Real.exp (-(birth - death) * t)) /
          (birth - death * Real.exp (-(birth - death) * t)) :=
        (le_div_iff_of_neg hden).mpr (by nlinarith)
      refine ⟨hp0, ?_, hq0, ?_⟩
      · apply (div_lt_one_of_neg hden).mpr
        nlinarith
      · apply (div_lt_one_of_neg hden).mpr
        nlinarith [mul_pos (sub_pos.mpr hlt) hex]
    · have he : Real.exp (-(birth - death) * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have hden : 0 < birth - death * Real.exp (-(birth - death) * t) := by nlinarith
      have he' : 0 ≤ 1 - Real.exp (-(birth - death) * t) := by linarith
      refine ⟨div_nonneg (mul_nonneg hd he') (le_of_lt hden), ?_,
        div_nonneg (mul_nonneg hb he') (le_of_lt hden), ?_⟩
      · apply (div_lt_one hden).mpr
        nlinarith
      · apply (div_lt_one hden).mpr
        nlinarith [mul_pos (sub_pos.mpr hgt) hex]

/-- This identifies the count-law dispersion parameter with the analytic rate
formula. The separate moment theorem identifies (p+q)/(1-p) with Var(X)/E[X]^2. -/
theorem birth_death_dispersion_parameters {birth death t : ℝ}
    (hb : 0 ≤ birth) (hd : 0 ≤ death) (ht : 0 ≤ t) :
    (extinctionProb birth death t + geometricRatio birth death t) /
      (1 - extinctionProb birth death t) = branchDispersion birth death t := by
  by_cases he : birth = death
  · have hden : 1 + birth * t ≠ 0 := ne_of_gt (by positivity : 0 < 1 + birth * t)
    simp only [extinctionProb, geometricRatio, branchDispersion, if_pos he]
    have h1 : 1 - birth * t / (1 + birth * t) = 1 / (1 + birth * t) := by
      field_simp [hden]
      ring
    rw [h1]
    field_simp [hden]
    <;> ring
  · have hden := rateDenominator_ne_zero hb hd ht he
    have hr : birth - death ≠ 0 := sub_ne_zero.mpr he
    simp only [extinctionProb, geometricRatio, branchDispersion, if_neg he]
    generalize hz : Real.exp (-(birth - death) * t) = z at hden ⊢
    have h1 : 1 - death * (1 - z) / (birth - death * z) =
        (birth - death) / (birth - death * z) := by
      field_simp [hden]
      ring
    rw [h1]
    field_simp [hden, hr]
    <;> ring

end GDLPooled

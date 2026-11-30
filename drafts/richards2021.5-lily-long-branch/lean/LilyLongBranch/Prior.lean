import LilyLongBranch.Fourier

namespace LilyLongBranch

noncomputable section

theorem retention_bounds {rate ν : ℝ} (hrate : 0 < rate) (hν : 0 < ν) :
    0 < retention rate ν ∧ retention rate ν ≤ 1 := by
  unfold retention
  constructor
  · positivity
  · apply (div_le_one (by positivity : 0 < rate + 2 * ν)).2
    linarith

theorem coefficient_scale_bounds {rate ν : ℝ} (hrate : 0 < rate) (hν : 0 < ν) :
    0 < coefficientScale rate ν ∧ coefficientScale rate ν ≤ 2 / ν := by
  obtain ⟨hκ, hκ1⟩ := retention_bounds hrate hν
  unfold coefficientScale
  constructor
  · positivity
  · exact (div_le_div_iff_of_pos_right hν).2 (by linarith)

theorem cherry_error_identity {rate ν β : ℝ} (hrate : 0 < rate)
    (hν : 0 < ν) (hβ : 0 ≤ β) :
    coefficientScale rate ν * β - cherryCoefficient rate ν β =
      4 * retention rate ν * β ^ 2 / (ν * (2 * β + ν)) := by
  unfold coefficientScale cherryCoefficient
  field_simp [ne_of_gt hν, ne_of_gt (show 0 < 2 * β + ν by positivity),
    ne_of_gt (show 0 < 4 * β + 2 * ν by positivity)]
  <;> ring

theorem cherry_coefficient_error {rate ν β : ℝ} (hrate : 0 < rate)
    (hν : 0 < ν) (hβ : 0 ≤ β) :
    |cherryCoefficient rate ν β - coefficientScale rate ν * β| ≤
      4 * (β / ν) ^ 2 := by
  obtain ⟨hκ, hκ1⟩ := retention_bounds hrate hν
  rw [abs_sub_comm, cherry_error_identity hrate hν hβ, abs_of_nonneg (by positivity)]
  have hd : 0 < ν * (2 * β + ν) := by positivity
  apply (div_le_iff₀ hd).2
  have hn : 0 ≤ β ^ 2 := sq_nonneg β
  have hsmall : retention rate ν * β ^ 2 ≤ β ^ 2 := by nlinarith
  have hden : ν ^ 2 ≤ ν * (2 * β + ν) := by nlinarith
  have hratio : 4 * (β / ν) ^ 2 * ν ^ 2 = 4 * β ^ 2 := by
    field_simp [ne_of_gt hν] <;> ring
  nlinarith [mul_le_mul_of_nonneg_left hden (show 0 ≤ 4 * (β / ν) ^ 2 by positivity)]

private lemma fraction_at_least_two {r ν w v : ℝ}
    (hr : 0 < r) (hν : 0 < ν) (hw : 2 ≤ w)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ r * v / (r + ν * w) ∧
      r * v / (r + ν * w) ≤ r / (r + 2 * ν) := by
  have hw0 : 0 ≤ w := by linarith
  have hd : 0 < r + ν * w := by positivity
  have hd2 : 0 < r + 2 * ν := by positivity
  constructor
  · positivity
  · calc
      _ ≤ r / (r + ν * w) := (div_le_div_iff_of_pos_right hd).2 (by nlinarith)
      _ ≤ r / (r + 2 * ν) := div_le_div_of_nonneg_left hr.le hd2 (by nlinarith)

/-- The exact competing-clock expression is bounded uniformly in all
continuation values u,v in [0,1]. -/
theorem race_value_bound {r rate ν w₄ w₃ u v : ℝ}
    (hr : 0 < r) (hrate : 0 ≤ rate) (hν : 0 < ν)
    (hw₄ : 2 ≤ w₄) (hw₃ : 2 ≤ w₃)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ raceValue r rate ν w₄ w₃ u v ∧
      raceValue r rate ν w₄ w₃ u v ≤ r / (r + 2 * ν) := by
  have hw40 : 0 ≤ w₄ := by linarith
  have hw30 : 0 ≤ w₃ := by linarith
  obtain ⟨hi0, hi⟩ := fraction_at_least_two hr hν hw₃ hv0 hv1
  have hd : 0 < r + rate + ν * w₄ := by positivity
  have hd2 : 0 < r + 2 * ν := by positivity
  have hb0 : 0 ≤ r / (r + 2 * ν) := by positivity
  have he : r + rate * (r / (r + 2 * ν)) =
      (r / (r + 2 * ν)) * (r + rate + 2 * ν) := by
    field_simp [ne_of_gt hd2]; ring
  unfold raceValue
  constructor
  · positivity
  · apply (div_le_iff₀ hd).2
    calc
      _ ≤ r + rate * (r / (r + 2 * ν)) := by nlinarith
      _ = _ := he
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) hb0

theorem two_phase_bound {β rate ν w₄ w₃ u v : ℝ}
    (hβ : 0 < β) (hrate : 0 ≤ rate) (hν : 0 < ν)
    (hw₄ : 2 ≤ w₄) (hw₃ : 2 ≤ w₃)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ twoPhaseCoefficient β rate ν w₄ w₃ u v ∧
      twoPhaseCoefficient β rate ν w₄ w₃ u v ≤ 3 * (β / ν) ^ 2 := by
  have hw40 : 0 ≤ w₄ := by linarith
  obtain ⟨hr0, hr⟩ := race_value_bound (show 0 < 3 * β by positivity)
    hrate hν hw₄ hw₃ hu0 hu1 hv0 hv1
  have hfirst : 0 ≤ 4 * β / (4 * β + ν * w₄) := by positivity
  have hfirst' : 4 * β / (4 * β + ν * w₄) ≤ 2 * β / ν := by
    have hden : 0 < 4 * β + ν * w₄ := by positivity
    apply (div_le_iff₀ hden).2
    have he : (2 * β / ν) * (2 * ν) = 4 * β := by
      field_simp [ne_of_gt hν] <;> ring
    nlinarith [mul_le_mul_of_nonneg_left (show 2 * ν ≤ 4 * β + ν * w₄ by nlinarith)
      (show 0 ≤ 2 * β / ν by positivity)]
  have hsecond : 3 * β / (3 * β + 2 * ν) ≤ 3 * β / (2 * ν) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  unfold twoPhaseCoefficient
  constructor
  · exact mul_nonneg hfirst hr0
  · calc
      _ ≤ (2 * β / ν) * (3 * β / (2 * ν)) :=
        mul_le_mul hfirst' (hr.trans hsecond) hr0 (by positivity)
      _ = _ := by field_simp [ne_of_gt hν] <;> ring

/-- A fixed prior-model table receives its first-order certificate from the
literal zero and cherry coefficients and the two-phase continuation formula. -/
theorem prior_density_certificate {c : FourierIndex → ℝ} {rate ν β : ℝ}
    (hrate : 0 < rate) (hν : 0 < ν) (hβ : 0 < β)
    (hz : c zeroIndex = 1)
    (hc : ∀ g, firstCherry g → c g = cherryCoefficient rate ν β)
    (ho : ∀ g, g ≠ zeroIndex → ¬firstCherry g →
      ∃ w₄ w₃ u v : ℝ, 2 ≤ w₄ ∧ 2 ≤ w₃ ∧ 0 ≤ u ∧ u ≤ 1 ∧
        0 ≤ v ∧ v ≤ 1 ∧ c g = twoPhaseCoefficient β rate ν w₄ w₃ u v)
    (x : Word) :
    |density c x - (1 + coefficientScale rate ν * β * pairStatistic (x 2) (x 3))| ≤
      192 * (β / ν) ^ 2 := by
  apply density_remainder (by positivity) hz
  · intro g hg
    rw [hc g hg]
    exact cherry_coefficient_error hrate hν hβ.le
  · intro g hg hg'
    obtain ⟨w₄,w₃,u,v,hw₄,hw₃,hu0,hu1,hv0,hv1,he⟩ := ho g hg hg'
    obtain ⟨h0,h1⟩ := two_phase_bound hβ hrate.le hν hw₄ hw₃ hu0 hu1 hv0 hv1
    rw [he, abs_of_nonneg h0]
    exact h1

/-- The model constructor satisfies the Fourier remainder for every possible
bounded continuation; no remainder estimate is assumed as a premise. -/
theorem continuation_density_certificate {rate ν β : ℝ}
    (hrate : 0 < rate) (hν : 0 < ν) (hβ : 0 < β)
    (c : ContinuationData) (x : Word) :
    |density (continuationTable rate ν β c) x -
      (1 + coefficientScale rate ν * β * pairStatistic (x 2) (x 3))| ≤
        192 * (β / ν) ^ 2 := by
  apply prior_density_certificate hrate hν hβ
  · simp [continuationTable]
  · intro g hg
    have hne : g ≠ zeroIndex := by
      intro he
      subst g
      simpa [firstCherry, zeroIndex] using hg
    simp [continuationTable, hne, hg]
  · intro g hne hc
    have hcharges := noncherry_has_two_charges g hne hc
    have hfour : (2 : ℝ) ≤ chargedFour g := by
      exact_mod_cast hcharges.1
    have hthree : (2 : ℝ) ≤ chargedThree g := by
      exact_mod_cast hcharges.2
    exact ⟨chargedFour g, chargedThree g, c.unmerged g, c.merged g,
      hfour, hthree, c.unmerged_nonneg g, c.unmerged_le_one g,
      c.merged_nonneg g, c.merged_le_one g,
      by simp [continuationTable, hne, hc]⟩

end
end LilyLongBranch

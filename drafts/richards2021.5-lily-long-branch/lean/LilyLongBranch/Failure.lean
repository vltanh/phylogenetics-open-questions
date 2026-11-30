import LilyLongBranch.Posterior

open scoped Topology

namespace LilyLongBranch

noncomputable section
open Filter

theorem prior_log_certificate {c : FourierIndex → ℝ} {rate ν β : ℝ}
    (hrate : 0 < rate) (hν : 0 < ν) (hβ : 0 < β) (hsmall : β / ν ≤ 1 / 32)
    (hz : c zeroIndex = 1)
    (hc : ∀ g, firstCherry g → c g = cherryCoefficient rate ν β)
    (ho : ∀ g, g ≠ zeroIndex → ¬firstCherry g →
      ∃ w₄ w₃ u v : ℝ, 2 ≤ w₄ ∧ 2 ≤ w₃ ∧ 0 ≤ u ∧ u ≤ 1 ∧
        0 ≤ v ∧ v ≤ 1 ∧ c g = twoPhaseCoefficient β rate ν w₄ w₃ u v)
    (x : Word) :
    0 < density c x ∧
      |Real.log (density c x) - coefficientScale rate ν * β * pairStatistic (x 2) (x 3)| ≤
        512 * (β / ν) ^ 2 := by
  have hd := prior_density_certificate hrate hν hβ hz hc ho x
  obtain ⟨ha0,ha1⟩ := coefficient_scale_bounds hrate hν
  have ht : coefficientScale rate ν * β ≤ 2 * (β / ν) := by
    have h := mul_le_mul_of_nonneg_right ha1 hβ.le
    convert h using 1 <;> ring
  exact log_density_remainder (by positivity) hsmall (by positivity) ht
    (pair_statistic_bound _ _) hd

theorem continuation_log_certificate {rate ν β : ℝ}
    (hrate : 0 < rate) (hν : 0 < ν) (hβ : 0 < β) (hsmall : β / ν ≤ 1 / 32)
    (c : ContinuationData) (x : Word) :
    0 < density (continuationTable rate ν β c) x ∧
      |Real.log (density (continuationTable rate ν β c) x) -
        coefficientScale rate ν * β * pairStatistic (x 2) (x 3)| ≤
        512 * (β / ν) ^ 2 := by
  have hd := continuation_density_certificate hrate hν hβ c x
  obtain ⟨ha0,ha1⟩ := coefficient_scale_bounds hrate hν
  have ht : coefficientScale rate ν * β ≤ 2 * (β / ν) := by
    have h := mul_le_mul_of_nonneg_right ha1 hβ.le
    convert h using 1 <;> ring
  exact log_density_remainder (by positivity) hsmall (by positivity) ht
    (pair_statistic_bound _ _) hd

/-- Converts the literal candidate-kernel certificates and the true pair
moments into one gap against every bad rooted candidate. -/
theorem candidate_score_gap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : Word → ℝ} {q S : ι → Word → ℝ} {β : ι → ℝ}
    {a κ b e C : ℝ} (ha : 0 < a) (hκ : 0 < κ) (hb : 0 < b)
    (hC : 0 ≤ C) (he0 : 0 ≤ e) (he : e ≤ κ / 8)
    (hsmall : C * b ≤ 3 * a * κ / 16)
    (hp : ∀ x, 0 ≤ p x) (hnorm : ∑ x, p x = 1)
    (hβ0 : ∀ i, 0 ≤ β i) (hβb : ∀ i, β i ≤ b)
    (herr : ∀ i x, |Real.log (256 * q i x) - a * β i * S i x| ≤ C * (β i) ^ 2)
    (A : Finset ι) (j : ι) (hβj : b / 2 ≤ β j)
    (hgood : 3 * κ ≤ finiteMean p (S j))
    (hbad : ∀ i ∈ A, finiteMean p (S i) ≤ 3 * e) :
    ∀ i ∈ A, 3 * a * κ * b / 4 ≤ score p (q j) - score p (q i) := by
  have hgerr := score_error hp hnorm (herr j)
  have hg : 3 * a * κ * β j - C * (β j) ^ 2 ≤ score p (q j) := by
    have h := mul_le_mul_of_nonneg_left hgood (mul_nonneg ha.le (hβ0 j))
    have hlow := (abs_le.mp hgerr).1
    nlinarith
  intro i hi
  have hierr := score_error hp hnorm (herr i)
  have hiupper := (abs_le.mp hierr).2
  have hm : a * β i * finiteMean p (S i) ≤ a * β i * (3 * e) :=
    mul_le_mul_of_nonneg_left (hbad i hi) (mul_nonneg ha.le (hβ0 i))
  have hlinear : a * β i * (3 * e) ≤ 3 * a * e * b := by
    nlinarith [mul_le_mul_of_nonneg_left (hβb i) (show 0 ≤ 3 * a * e by positivity)]
  have hsquare : (β i) ^ 2 ≤ b ^ 2 := by
    have h := pow_le_pow_left₀ (hβ0 i) (hβb i) 2
    exact h
  have hquad := mul_le_mul_of_nonneg_left hsquare hC
  have hibad : score p (q i) ≤ 3 * a * e * b + C * b ^ 2 := by nlinarith
  exact (long_branch_score_gap ha hκ hb (hβ0 j) hβj (hβb j) hC he0 he hsmall hg hibad).1

/-- Main analytic assembly. q is the published prior-averaged table, whose
explicit Fourier certificates are supplied by the preceding results. The
generative MSC interpretation and SLLN are recorded separately in the paper. -/
theorem lily_long_branch_inconsistency {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : Word → ℝ} {q S : ι → Word → ℝ} {β : ι → ℝ}
    {a κ b e C : ℝ} (ha : 0 < a) (hκ : 0 < κ) (hb : 0 < b)
    (hC : 0 ≤ C) (he0 : 0 ≤ e) (he : e ≤ κ / 8)
    (hsmall : C * b ≤ 3 * a * κ / 16)
    (hp : ∀ x, 0 ≤ p x) (hnorm : ∑ x, p x = 1)
    (hβ0 : ∀ i, 0 ≤ β i) (hβb : ∀ i, β i ≤ b)
    (herr : ∀ i x, |Real.log (256 * q i x) - a * β i * S i x| ≤ C * (β i) ^ 2)
    (A : Finset ι) (j : ι) (hβj : b / 2 ≤ β j)
    (hgood : 3 * κ ≤ finiteMean p (S j))
    (hbad : ∀ i ∈ A, finiteMean p (S i) ≤ 3 * e)
    (prior : ι → ℝ) (hprior : ∀ i, 0 < prior i)
    {sN : ℕ → ι → ℝ}
    (hs : ∀ i, Tendsto (fun n => sN n i) atTop (𝓝 (score p (q i)))) :
    Tendsto (fun n => posteriorMass prior (sN n) n A) atTop (𝓝 0) := by
  have hg := candidate_score_gap ha hκ hb hC he0 he hsmall hp hnorm
    hβ0 hβb herr A j hβj hgood hbad
  apply grouped_posterior_vanishes prior hprior (by positivity : 0 < 3 * a * κ * b / 4) hs A j
  intro i hi
  linarith [hg i hi]

end
end LilyLongBranch

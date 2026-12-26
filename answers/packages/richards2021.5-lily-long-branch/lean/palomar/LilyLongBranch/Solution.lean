import LilyLongBranch.Failure


open scoped Topology

open LilyLongBranch Filter

namespace LilyLongBranchChallenge

theorem sign_abs (g : FourierIndex) (x : Word) : |sign g x| = 1 := by
  exact LilyLongBranch.sign_abs g x

theorem zero_sign (x : Word) : sign zeroIndex x = 1 := by
  exact LilyLongBranch.zero_sign x

theorem fourier_counts : Fintype.card FourierIndex = 64 ∧
    (Finset.univ.filter firstCherry).card = 3 ∧
    (Finset.univ.filter (fun g : FourierIndex => g ≠ zeroIndex ∧ ¬firstCherry g)).card = 60 := by
  exact LilyLongBranch.fourier_counts

theorem cherry_character_sum (x : Word) :
    (∑ g : FourierIndex, if firstCherry g then sign g x else 0) =
      pairStatistic (x 2) (x 3) := by
  exact LilyLongBranch.cherry_character_sum x

theorem first_order_density (a β : ℝ) (x : Word) :
    density (firstOrder a β) x = 1 + a * β * pairStatistic (x 2) (x 3) := by
  exact LilyLongBranch.first_order_density a β x

theorem noncherry_has_two_charges : ∀ g : FourierIndex,
    g ≠ zeroIndex → ¬firstCherry g →
      2 ≤ ((if g.1 = 0 then 0 else 1) + (if g.2.1 = 0 then 0 else 1) +
        (if g.2.2 = 0 then 0 else 1) + (if fourth g = 0 then 0 else 1) : ℕ) ∧
      2 ≤ ((if g.1 = 0 then 0 else 1) + (if g.2.1 = 0 then 0 else 1) +
        (if xor4 g.2.2 (fourth g) = 0 then 0 else 1) : ℕ) := by
  exact LilyLongBranch.noncherry_has_two_charges

theorem pair_statistic_bound (a b : Letter) : |pairStatistic a b| ≤ 3 := by
  exact LilyLongBranch.pair_statistic_bound a b

theorem density_remainder {c : FourierIndex → ℝ} {a β b : ℝ}
    (hb : 0 ≤ b) (hz : c zeroIndex = 1)
    (hc : ∀ g, firstCherry g → |c g - a * β| ≤ 4 * b ^ 2)
    (ho : ∀ g, g ≠ zeroIndex → ¬firstCherry g → |c g| ≤ 3 * b ^ 2)
    (x : Word) :
    |density c x - (1 + a * β * pairStatistic (x 2) (x 3))| ≤ 192 * b ^ 2 := by
  exact LilyLongBranch.density_remainder hb hz hc ho x

theorem retention_bounds {rate ν : ℝ} (hrate : 0 < rate) (hν : 0 < ν) :
    0 < retention rate ν ∧ retention rate ν ≤ 1 := by
  exact LilyLongBranch.retention_bounds hrate hν

theorem coefficient_scale_bounds {rate ν : ℝ} (hrate : 0 < rate) (hν : 0 < ν) :
    0 < coefficientScale rate ν ∧ coefficientScale rate ν ≤ 2 / ν := by
  exact LilyLongBranch.coefficient_scale_bounds hrate hν

theorem cherry_error_identity {rate ν β : ℝ} (hrate : 0 < rate)
    (hν : 0 < ν) (hβ : 0 ≤ β) :
    coefficientScale rate ν * β - cherryCoefficient rate ν β =
      4 * retention rate ν * β ^ 2 / (ν * (2 * β + ν)) := by
  exact LilyLongBranch.cherry_error_identity hrate hν hβ

theorem cherry_coefficient_error {rate ν β : ℝ} (hrate : 0 < rate)
    (hν : 0 < ν) (hβ : 0 ≤ β) :
    |cherryCoefficient rate ν β - coefficientScale rate ν * β| ≤
      4 * (β / ν) ^ 2 := by
  exact LilyLongBranch.cherry_coefficient_error hrate hν hβ

theorem race_value_bound {r rate ν w₄ w₃ u v : ℝ}
    (hr : 0 < r) (hrate : 0 ≤ rate) (hν : 0 < ν)
    (hw₄ : 2 ≤ w₄) (hw₃ : 2 ≤ w₃)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ raceValue r rate ν w₄ w₃ u v ∧
      raceValue r rate ν w₄ w₃ u v ≤ r / (r + 2 * ν) := by
  exact LilyLongBranch.race_value_bound hr hrate hν hw₄ hw₃ hu0 hu1 hv0 hv1

theorem two_phase_bound {β rate ν w₄ w₃ u v : ℝ}
    (hβ : 0 < β) (hrate : 0 ≤ rate) (hν : 0 < ν)
    (hw₄ : 2 ≤ w₄) (hw₃ : 2 ≤ w₃)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ twoPhaseCoefficient β rate ν w₄ w₃ u v ∧
      twoPhaseCoefficient β rate ν w₄ w₃ u v ≤ 3 * (β / ν) ^ 2 := by
  exact LilyLongBranch.two_phase_bound hβ hrate hν hw₄ hw₃ hu0 hu1 hv0 hv1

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
  exact LilyLongBranch.prior_density_certificate hrate hν hβ hz hc ho x

theorem continuation_density_certificate {rate ν β : ℝ}
    (hrate : 0 < rate) (hν : 0 < ν) (hβ : 0 < β)
    (c : ContinuationData) (x : Word) :
    |density (continuationTable rate ν β c) x -
      (1 + coefficientScale rate ν * β * pairStatistic (x 2) (x 3))| ≤
        192 * (β / ν) ^ 2 := by
  exact LilyLongBranch.continuation_density_certificate hrate hν hβ c x

theorem pair_attenuation (r s : ℝ) (x y : Letter) :
    (∑ u : Letter, ∑ v : Letter, jc r x u * jc s y v * pairStatistic u v) =
      r * s * pairStatistic x y := by
  exact LilyLongBranch.pair_attenuation r s x y

theorem pair_mean_identity {p : Word → ℝ} (hp : ∑ x, p x = 1) (i j : Fin 4) :
    finiteMean p (fun x => pairStatistic (x i) (x j)) =
      4 * (∑ x : Word, if x i = x j then p x else 0) - 1 := by
  exact LilyLongBranch.pair_mean_identity hp i j

theorem log_density_remainder {D t s b : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 32)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 2 * b) (hs : |s| ≤ 3)
    (hD : |D - (1 + t * s)| ≤ 192 * b ^ 2) :
    0 < D ∧ |Real.log D - t * s| ≤ 512 * b ^ 2 := by
  exact LilyLongBranch.log_density_remainder hb0 hb1 ht0 ht1 hs hD

theorem balanced_density_remainder {D₁ D₂ t s₁ s₂ B : ℝ}
    (h₁ : |D₁ - (1 + t * s₁)| ≤ B)
    (h₂ : |D₂ - (1 + t * s₂)| ≤ B) :
    |(D₁ + D₂) / 2 - (1 + t * ((s₁ + s₂) / 2))| ≤ B := by
  exact LilyLongBranch.balanced_density_remainder h₁ h₂

theorem balanced_statistic_bound {s₁ s₂ : ℝ}
    (h₁ : |s₁| ≤ 3) (h₂ : |s₂| ≤ 3) : |(s₁ + s₂) / 2| ≤ 3 := by
  exact LilyLongBranch.balanced_statistic_bound h₁ h₂

theorem finite_mean_error {p f g : Word → ℝ} {B : ℝ}
    (hp : ∀ x, 0 ≤ p x) (hnorm : ∑ x, p x = 1)
    (h : ∀ x, |f x - g x| ≤ B) :
    |finiteMean p f - finiteMean p g| ≤ B := by
  exact LilyLongBranch.finite_mean_error hp hnorm h

theorem score_error {p q S : Word → ℝ} {t B : ℝ}
    (hp : ∀ x, 0 ≤ p x) (hnorm : ∑ x, p x = 1)
    (h : ∀ x, |Real.log (256 * q x) - t * S x| ≤ B) :
    |score p q - t * finiteMean p S| ≤ B := by
  exact LilyLongBranch.score_error hp hnorm h

theorem long_branch_score_gap {a κ b βA e C good bad : ℝ}
    (ha : 0 < a) (hκ : 0 < κ) (hb : 0 < b)
    (hA0 : 0 ≤ βA) (hA : b / 2 ≤ βA) (hAb : βA ≤ b)
    (hC : 0 ≤ C) (he : 0 ≤ e) (heκ : e ≤ κ / 8)
    (hsmall : C * b ≤ 3 * a * κ / 16)
    (hgood : 3 * a * κ * βA - C * βA ^ 2 ≤ good)
    (hbad : bad ≤ 3 * a * e * b + C * b ^ 2) :
    3 * a * κ * b / 4 ≤ good - bad ∧ bad < good := by
  exact LilyLongBranch.long_branch_score_gap ha hκ hb hA0 hA hAb hC he heκ hsmall hgood hbad

theorem empirical_denominators {d : Fin 6 → ℝ}
    (hd : ∀ i, 0 ≤ d i) (hord : Monotone d) :
    asymDenominator d ≤ 2 * symDenominator d ∧
      printedAsymDenominator d ≤ 2 * symDenominator d ∧
      asymDenominator d ≤ printedAsymDenominator d := by
  exact LilyLongBranch.empirical_denominators hd hord

theorem empirical_beta_comparison {d : Fin 6 → ℝ}
    (hd : ∀ i, 0 ≤ d i) (hord : Monotone d)
    (hDs : 0 < symDenominator d) (hDa : 0 < asymDenominator d) :
    (0 < betaAsym d ∧ max (betaSym d) (betaAsym d) / 2 ≤ betaAsym d) ∧
    (0 < betaAsymPrinted d ∧ max (betaSym d) (betaAsymPrinted d) / 2 ≤ betaAsymPrinted d) := by
  exact LilyLongBranch.empirical_beta_comparison hd hord hDs hDa

theorem empirical_denominator_lower {d : Fin 6 → ℝ} {v : ℝ}
    (hd : ∀ i, 0 ≤ d i)
    (hv : ∀ i : Fin 6, 1 ≤ i → v ≤ d i) :
    3 * v ≤ symDenominator d ∧ 3 * v ≤ asymDenominator d ∧
      3 * v ≤ printedAsymDenominator d := by
  exact LilyLongBranch.empirical_denominator_lower hd hv

theorem empirical_beta_upper {d : Fin 6 → ℝ} {ν R : ℝ}
    (hν : 0 < ν) (hR : 0 < R) (hd : ∀ i, 0 ≤ d i)
    (hfast : ∀ i : Fin 6, 1 ≤ i → R / (2 * ν) ≤ d i) :
    max (betaSym d) (betaAsym d) ≤ 2 * ν / R ∧
      max (betaSym d) (betaAsymPrinted d) ≤ 2 * ν / R := by
  exact LilyLongBranch.empirical_beta_upper hν hR hd hfast

theorem exp_negative_threshold {R κ : ℝ} (hκ : 0 < κ)
    (hR : Real.log (8 / κ) ≤ R) : Real.exp (-R) ≤ κ / 8 := by
  exact LilyLongBranch.exp_negative_threshold hκ hR

theorem terminal_threshold {rate ν κ R b : ℝ}
    (hrate : 0 < rate) (hν : 0 < ν) (hκ : 0 < κ)
    (hR64 : 64 ≤ R)
    (hRlarge : 8192 ≤ 3 * retention rate ν * κ * R)
    (hb0 : 0 ≤ b) (hb : b ≤ 2 * ν / R) :
    b / ν ≤ 1 / 32 ∧ (512 / ν ^ 2) * b ≤ 3 * coefficientScale rate ν * κ / 16 := by
  exact LilyLongBranch.terminal_threshold hrate hν hκ hR64 hRlarge hb0 hb

theorem estimated_score_tendsto {Θ : Type*} [TopologicalSpace Θ]
    {p : Word → ℝ} {pN : ℕ → Word → ℝ} {θ : Θ} {θN : ℕ → Θ}
    {q : Θ → Word → ℝ}
    (hp : ∀ x, Tendsto (fun n => pN n x) atTop (𝓝 (p x)))
    (hθ : Tendsto θN atTop (𝓝 θ))
    (hq : ∀ x, ContinuousAt (fun t => q t x) θ)
    (hpos : ∀ x, 0 < q θ x) :
    Tendsto (fun n => score (pN n) (q (θN n))) atTop (𝓝 (score p (q θ))) := by
  exact LilyLongBranch.estimated_score_tendsto hp hθ hq hpos

theorem posterior_mass_nonnegative {ι : Type*} [Fintype ι] [DecidableEq ι]
    (prior : ι → ℝ) (hp : ∀ i, 0 ≤ prior i) (s : ι → ℝ) (n : ℝ) (A : Finset ι) :
    0 ≤ posteriorMass prior s n A := by
  exact LilyLongBranch.posterior_mass_nonnegative prior hp s n A

theorem posterior_gap_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (prior : ι → ℝ) (hp : ∀ i, 0 < prior i) (s : ι → ℝ)
    (n δ : ℝ) (hn : 0 ≤ n) (A : Finset ι) (j : ι)
    (hgap : ∀ i ∈ A, s i + δ ≤ s j) :
    posteriorMass prior s n A ≤
      ((∑ i ∈ A, prior i) / prior j) * Real.exp (-n * δ) := by
  exact LilyLongBranch.posterior_gap_bound prior hp s n δ hn A j hgap

theorem eventual_score_gap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ι → ℝ} {sN : ℕ → ι → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hs : ∀ i, Tendsto (fun n => sN n i) atTop (𝓝 (s i)))
    (A : Finset ι) (j : ι) (hgap : ∀ i ∈ A, s i + δ ≤ s j) :
    ∀ᶠ n in atTop, ∀ i ∈ A, sN n i + δ / 2 ≤ sN n j := by
  exact LilyLongBranch.eventual_score_gap hδ hs A j hgap

theorem grouped_posterior_vanishes {ι : Type*} [Fintype ι] [DecidableEq ι]
    (prior : ι → ℝ) (hp : ∀ i, 0 < prior i)
    {s : ι → ℝ} {sN : ℕ → ι → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hs : ∀ i, Tendsto (fun n => sN n i) atTop (𝓝 (s i)))
    (A : Finset ι) (j : ι) (hgap : ∀ i ∈ A, s i + δ ≤ s j) :
    Tendsto (fun n => posteriorMass prior (sN n) n A) atTop (𝓝 0) := by
  exact LilyLongBranch.grouped_posterior_vanishes prior hp hδ hs A j hgap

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
  exact LilyLongBranch.prior_log_certificate hrate hν hβ hsmall hz hc ho x

theorem continuation_log_certificate {rate ν β : ℝ}
    (hrate : 0 < rate) (hν : 0 < ν) (hβ : 0 < β) (hsmall : β / ν ≤ 1 / 32)
    (c : ContinuationData) (x : Word) :
    0 < density (continuationTable rate ν β c) x ∧
      |Real.log (density (continuationTable rate ν β c) x) -
        coefficientScale rate ν * β * pairStatistic (x 2) (x 3)| ≤
        512 * (β / ν) ^ 2 := by
  exact LilyLongBranch.continuation_log_certificate hrate hν hβ hsmall c x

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
  exact LilyLongBranch.candidate_score_gap ha hκ hb hC he0 he hsmall hp hnorm hβ0 hβb herr A j hβj hgood hbad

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
  exact LilyLongBranch.lily_long_branch_inconsistency ha hκ hb hC he0 he hsmall hp hnorm hβ0 hβb herr A j hβj hgood hbad prior hprior hs

end LilyLongBranchChallenge

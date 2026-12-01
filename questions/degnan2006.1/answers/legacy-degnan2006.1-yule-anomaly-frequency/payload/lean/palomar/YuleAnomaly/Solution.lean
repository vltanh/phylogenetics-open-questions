import YuleAnomaly.Main

/-! Uncompiled complete proof draft; statements agree verbatim with Challenge. -/
namespace YuleAnomalyChallenge
open YuleAnomaly

theorem pair_budget (xs : List ℝ) :
    withinPairs xs + crossPairs xs = xs.sum * (xs.sum - 1) / 2 := by
  exact YuleAnomaly.pair_budget xs

theorem crossPairs_mono {xs ys : List ℝ}
    (h : List.Forall₂ (fun x y => 0 ≤ x ∧ x ≤ y) xs ys) :
    0 ≤ xs.sum ∧ xs.sum ≤ ys.sum ∧ crossPairs xs ≤ crossPairs ys := by
  exact YuleAnomaly.crossPairs_mono h

theorem density_envelope {R S D : ℝ} (h : R - S ≤ D) :
    Real.exp (-S) ≤ Real.exp D * Real.exp (-R) := by
  exact YuleAnomaly.density_envelope h

theorem logarithmic_certificate {B D Z a b p q : ℝ}
    (hZ : 0 < Z) (ha : 0 < a) (hb : 0 < b)
    (hp : p ≤ Real.exp D * a / Z) (hq : Real.exp (-B) * b / Z ≤ q)
    (gap : B + D < Real.log (b / a)) : p < q := by
  exact YuleAnomaly.logarithmic_certificate hZ ha hb hp hq gap

theorem rational_height_test {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : t < 1 - a / b) : t < Real.log (b / a) := by
  exact YuleAnomaly.rational_height_test ha hb h

theorem counts_normalization (m : ℕ) : (counts m).sum = m.factorial := by
  exact YuleAnomaly.counts_normalization m

theorem secondMass_recurrence (m : ℕ) :
    secondMass (m + 1) = ((List.finRange (m + 1)).map fun k =>
      (Nat.choose m k.val) ^ 2 * secondMass k.val * secondMass (m - k.val)).sum := by
  exact YuleAnomaly.secondMass_recurrence m

theorem maxRankings_recurrence (m : ℕ) :
    maxRankings (m + 1) = maxCount ((List.finRange (m + 1)).map fun k =>
      Nat.choose m k.val * maxRankings k.val * maxRankings (m - k.val)) := by
  exact YuleAnomaly.maxRankings_recurrence m

theorem moment_certificate (K : ℕ) (xs : List ℕ) (v : ℝ) (f : ℕ → ℝ)
    (hK : 0 < K) (hS : 0 < xs.sum) (hv0 : 0 ≤ v)
    (hf : ∀ h ∈ xs, 0 ≤ f h) (hv : ∀ h ∈ xs, h ≤ K → v ≤ f h) :
    max 0 (1 - (((squareMass xs : ℝ) / xs.sum) - 1) / K) * v ≤
      (xs.map fun (h : ℕ) => (h : ℝ) * f h).sum / xs.sum := by
  exact YuleAnomaly.moment_certificate K xs v f hK hS hv0 hf hv

theorem heightCDF_antitone (m : ℕ) :
    AntitoneOn (heightCDF m) (Set.Icc (0 : ℝ) 1) := by
  exact YuleAnomaly.heightCDF_antitone m

theorem certificate_rate_mono (m : ℕ) {t a b : ℝ} (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    heightCDF m (Real.exp (-a * t)) ≤ heightCDF m (Real.exp (-b * t)) := by
  exact YuleAnomaly.certificate_rate_mono m ht ha hab

theorem rational_cdf_identity (m : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    heightCDF m (1 / (1 + a)) = a ^ m * (a + (m : ℝ) + 1) / (1 + a) ^ (m + 1) := by
  exact YuleAnomaly.rational_cdf_identity m ha

theorem logarithm_factor_bounds (rs : List ℝ) (h : ∀ r ∈ rs, 0 < r) :
    lowerLog rs ≤ Real.log rs.prod ∧ Real.log rs.prod ≤ upperLog rs := by
  exact YuleAnomaly.logarithm_factor_bounds rs h

theorem exp_upper_rational {a : ℝ} (ha : 0 ≤ a) {J : ℕ} (hJ : 0 < J) :
    Real.exp (-a) ≤ ((1 + a / (J : ℝ)) ^ J)⁻¹ := by
  exact YuleAnomaly.exp_upper_rational ha hJ

theorem exp_lower_rational {b : ℝ} (hb : 0 ≤ b) {J : ℕ} (hJ : 0 < J)
    (hbJ : b ≤ (J : ℝ)) : (1 - b / (J : ℝ)) ^ J ≤ Real.exp (-b) := by
  exact YuleAnomaly.exp_lower_rational hb hJ hbJ

theorem survival_enclosure (m : ℕ) {l z u : ℝ}
    (hl : l ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hlz : l ≤ z) (hzu : z ≤ u) :
    heightCDF m u ≤ heightCDF m z ∧ heightCDF m z ≤ heightCDF m l := by
  exact YuleAnomaly.survival_enclosure m hl hz hu hlz hzu

end YuleAnomalyChallenge

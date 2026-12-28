module

public import RareTransfer.Concentration
public import RareTransfer.OneSite

public section

namespace RareTransferChallenge

open RareTransfer

theorem worst_margin {X : Type} [Fintype X] [Nonempty X]
    (p g : X → ℝ) (hp : IsLaw p) (eta : ℝ) (etaLower : 0 ≤ eta) (etaUpper : eta ≤ 1) :
    (∀ q : X → ℝ, IsLaw q →
      (1 - eta) * expect p g - eta * adverse g ≤ expect (mixture eta p q) g) ∧
    ∃ q : X → ℝ, IsLaw q ∧
      expect (mixture eta p q) g = (1 - eta) * expect p g - eta * adverse g := by
  exact RareTransfer.worst_margin p g hp eta etaLower etaUpper

theorem sharp_radius {X T : Type} [Fintype X] [Nonempty X]
    (p : X → ℝ) (hp : IsLaw p) (g : T → X → ℝ) (target : T)
    (positive : ∀ t, t ≠ target → 0 < expect p (g t))
    (adversePositive : ∀ t, t ≠ target → 0 < adverse (g t))
    (eta : ℝ) (etaLower : 0 ≤ eta) (etaUpper : eta ≤ 1) :
    (∀ (q : X → ℝ), IsLaw q → ∀ t, t ≠ target → 0 < expect (mixture eta p q) (g t))
      ↔ ∀ t, t ≠ target → eta < pairRadius p (g t) := by
  exact RareTransfer.sharp_radius p hp g target positive adversePositive eta etaLower etaUpper

theorem rate_threshold {X : Type} [Fintype X] [Nonempty X]
    (p g : X → ℝ) (hp : IsLaw p) (positive : 0 < expect p g)
    (adversePositive : 0 < adverse g) (intensity : ℝ) (nonnegative : 0 ≤ intensity)
    (belowThreshold : intensity < Real.log (1 + expect p g / adverse g)) :
    ∀ q : X → ℝ, IsLaw q →
      0 < expect (mixture (transferChance intensity) p q) g := by
  exact RareTransfer.rate_threshold p g hp positive adversePositive intensity nonnegative belowThreshold

theorem finite_sample_bound {X : Type} [Fintype X] {k : ℕ}
    (p : Fin k → X → ℝ) (laws : ∀ i, IsLaw (p i))
    (g : Fin k → Split → X → ℝ) (target : Split)
    (gamma C : ℝ) (positiveGap : 0 < gamma) (positiveBound : 0 < C)
    (meanBound : ∀ i t, t ≠ target → gamma ≤ expect (p i) (g i t))
    (rangeBound : ∀ i t x, t ≠ target → |g i t x| ≤ C) :
    failingMass p g target ≤ 2 * Real.exp (-(k : ℝ) * gamma^2 / (2 * C^2)) := by
  exact RareTransfer.finite_sample_bound p laws g target gamma C positiveGap positiveBound meanBound rangeBound

theorem one_site_probability_gaps (rho : ℝ) :
    splitProbability rho .ac_bd - splitProbability rho .ab_cd = oneSiteGap rho ∧
    splitProbability rho .ac_bd - splitProbability rho .ad_bc =
      (1 - 2 * rho^3) * (rho - rho^3)^2 := by
  exact RareTransfer.one_site_probability_gaps rho

theorem one_site_filtered_radius (rho : ℝ) (positiveRho : 0 < rho) (smallRho : rho < 1 / 2)
    (eta : ℝ) (etaLower : 0 ≤ eta) (etaUpper : eta ≤ 1) :
    (∀ q : Alignment 1 → ℝ, IsLaw q → ∀ t, t ≠ wrong →
      0 < expect (mixture eta (baseline 1 rho) q) (methodMargin .filtered t))
      ↔ eta < oneSiteGap rho / (1 + oneSiteGap rho) := by
  exact RareTransfer.one_site_filtered_radius rho positiveRho smallRho eta etaLower etaUpper

end RareTransferChallenge

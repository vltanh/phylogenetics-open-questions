import ArbitraryBirth.Defs

open scoped BigOperators
open Filter MeasureTheory Set ArbitraryBirth

namespace ArbitraryBirthChallenge

/-- Equation (1), the backward equation of the minimal finite-word law. -/
theorem scalarFlow (rates : Rates) (prefix : Prefix) (z : ℂ) (hz : ‖z‖ < 1) :
    familyFlow rates prefix 0 z = z ∧
      ∀ t, 0 ≤ t →
        HasDerivWithinAt (fun s => familyFlow rates prefix s z)
          (branchingField rates prefix (familyFlow rates prefix t z)) (Ici 0) t := by
  sorry

/-- Equation (2), the three generating functions including founder status. -/
theorem markedFlow (rates : Rates) (prefix : Prefix) (z : ℂ) (hz : ‖z‖ < 1)
    (t : ℝ) (ht : 0 ≤ t) :
    let I := immigration rates prefix t z
    let founder := z * Complex.exp (-(rates.death : ℂ) * t) * I
    markedPGF rates prefix .immortal t z = z * I ∧
      markedPGF rates prefix .survives t z = founder ∧
      markedPGF rates prefix .dead t z = familyFlow rates prefix t z - founder := by
  sorry

/-- Equation (4), an exact conservation criterion for summable rates. -/
theorem conservativeIff (rates : Rates) :
    conservative rates ↔
      (∃ v ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Ioo v 1, 0 ≤ realBranch rates u) ∨
      (∃ v ∈ Ioo (0 : ℝ) 1,
        (∀ u ∈ Icc v 1, u < 1 → realBranch rates u < 0) ∧
        Tendsto (fun y : ℝ => ∫ u in v..y, (-realBranch rates u)⁻¹)
          (nhdsWithin 1 (Iio 1)) atTop) := by
  sorry

/-- Theorem 2, a finite first moment suffices for conservation. -/
theorem finiteMean (rates : Rates)
    (h : Summable (fun j : ℕ => (j + 1 : ℝ) * rates.birth j)) : conservative rates := by
  sorry

/-- Equation (5), the unique stationary length law when the integral converges. -/
theorem stationaryIff (rates : Rates) (hpos : 0 < rates.total) :
    (∃! p : ℕ → ℝ, stationary rates p) ↔
      (∀ u ∈ Ico (0 : ℝ) 1, 0 < realBranch rates u) ∧
      IntegrableOn
        (fun u => (rates.total - realBirth rates u) / realBranch rates u) (Ioo 0 1) := by
  sorry

/-- Equations (3) and (6), uniform rate-prefix approximation on a disk. -/
theorem prefixCertificate (rates : Rates) (t rho : ℝ) (ht : 0 ≤ t)
    (hlo : 0 < rho) (hhi : rho < 1) (z : ℂ) (hz : ‖z‖ ≤ rho)
    (J : ℕ) (mark : Mark) :
    ‖markedPGF rates none mark t z - markedPGF rates (some J) mark t z‖ ≤
      prefixError rates t rho J := by
  sorry

/-- Equation (7), the joint prefix, sample and Fourier alias error. -/
theorem coefficientCertificate (rates : Rates) (t rho delta : ℝ)
    (ht : 0 ≤ t) (hlo : 0 < rho) (hhi : rho < 1) (hdelta : 0 ≤ delta)
    (mark : Mark) (J M k : ℕ) (hk : k < M) (samples : ℕ → ℂ)
    (hs : ∀ i < M,
      ‖samples i - markedPGF rates (some J) mark t (samplePoint rho M i)‖ ≤ delta) :
    ‖fourierCoefficient rho M k samples - (markedProbability rates none mark t k : ℂ)‖ ≤
      rho ^ M + (rho ^ k)⁻¹ * (prefixError rates t rho J + delta) := by
  sorry

end ArbitraryBirthChallenge

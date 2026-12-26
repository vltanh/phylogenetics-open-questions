import InversionMoments

open scoped BigOperators
open InversionMoments
namespace InversionMomentsChallenge

theorem interval_character_average (n k length p : ℕ) (sign : Bool)
    (hn : 0 < n) (hLength : 1 ≤ length ∧ 2 * length ≤ n) (hp : p < n) :
    (∑ start ∈ Finset.range n,
      factor (angle n k) (invertPosition n p start length) (invertSign n p start length sign)) /
      (n : ℂ) =
    ((1 - kernel length (angle n k) / n : ℝ) : ℂ) * factor (angle n k) p sign := by
  sorry

/-- Distinct cosine values suffice for invertibility of the exposure design. -/
theorem design_isUnit {L : ℕ} (theta : Fin L → ℝ)
    (hDistinct : Function.Injective (fun i => Real.cos (theta i))) :
    IsUnit (design theta) := by
  sorry

theorem exposure_identifiable (L : ℕ) (theta : Fin L → ℝ)
    (hDistinct : Function.Injective (fun i => Real.cos (theta i)))
    (eta zeta : Fin L → ℝ)
    (hMoments : ∀ k, expectedMoment (theta k) eta = expectedMoment (theta k) zeta) :
    eta = zeta := by
  sorry

theorem logarithmic_recovery_bound (L : ℕ) (theta : Fin L → ℝ) (eta : Fin L → ℝ)
    (hEta : ∀ i, 0 ≤ eta i) (inverse : Matrix (Fin L) (Fin L) ℝ)
    (hInv : inverse * design theta = 1)
    (B epsilon floor : ℝ) (hB : rowBound inverse B) (hEpsilon : 0 ≤ epsilon)
    (hSmall : epsilon < Real.exp (-2 * pathHeight eta) / 2)
    (hFloor : 0 < floor ∧ floor ≤ Real.exp (-2 * pathHeight eta) / 2)
    (observed : Fin L → ℂ)
    (hClose : ∀ k, ‖observed k - (expectedMoment (theta k) eta : ℂ)‖ ≤ epsilon) :
    ∀ l : Fin L,
      |max 0 (∑ k : Fin L, inverse l k * clippedLog floor (observed k)) - eta l| ≤
        2 * Real.exp (2 * pathHeight eta) * B * epsilon := by
  sorry

end InversionMomentsChallenge

import PathTriplet.Core

open scoped BigOperators
open PathTriplet

namespace PathTripletChallenge

/-- Each spine segment survives once and each observed helper hair cancels. -/
theorem path_identity (m : ℕ) (g a : ℕ → ℝ)
    (hm : 0 < m) (hstart : a 0 = 0) (hfinish : a (m + 1) = 0) :
    shortContrast m (pathDistance g a) = ∑ k ∈ Finset.range (m + 1), g k := by
  apply PathTriplet.path_identity <;> assumption

/-- The three-point inversion recovers all three pair distances. -/
theorem limbs_invert (d12 d23 d13 : ℝ) :
    (limbs d12 d23 d13).left + (limbs d12 d23 d13).center = d12 ∧
    (limbs d12 d23 d13).center + (limbs d12 d23 d13).right = d23 ∧
    (limbs d12 d23 d13).left + (limbs d12 d23 d13).right = d13 := by
  apply PathTriplet.limbs_invert <;> assumption

/-- The relative signs' three moments determine their four class frequencies. -/
theorem classes_invert (f : Bool → Bool → ℝ)
    (hTotal : (∑ s : Bool, ∑ t : Bool, f s t) = 1) :
    classProb (moment f (fun s _ => spin s)) (moment f (fun _ t => spin t))
      (moment f (fun s t => spin s * spin t)) = f := by
  apply PathTriplet.classes_invert <;> assumption

/-- At an interior fit, the triplet law realizes the empirical multinomial optimum. -/
theorem interior_triplet_mle (f : Bool → Bool → ℝ)
    (hTotal : (∑ s : Bool, ∑ t : Bool, f s t) = 1)
    (hFreq : ∀ s t, 0 < f s t)
    (c12 c23 c13 : ℝ)
    (hc12 : c12 = moment f (fun s _ => spin s))
    (hc23 : c23 = moment f (fun _ t => spin t))
    (hc13 : c13 = moment f (fun s t => spin s * spin t))
    (h12 : 0 < c12) (h23 : 0 < c23) (h13 : 0 < c13)
    (p : Limbs) (hp : p = limbs (-Real.log c12) (-Real.log c23) (-Real.log c13))
    (hLeft : 0 < p.left) (hCenter : 0 < p.center) (hRight : 0 < p.right) :
    tripletLaw p = f ∧
      ∀ q : Limbs, 0 ≤ q.left → 0 ≤ q.center → 0 ≤ q.right →
        (∀ s t, 0 < tripletLaw q s t) →
        classLogLik f (tripletLaw q) ≤ classLogLik f (tripletLaw p) ∧
          (classLogLik f (tripletLaw q) = classLogLik f (tripletLaw p) ↔ q = p) := by
  apply PathTriplet.interior_triplet_mle <;> assumption

/-- One negative-log Taylor remainder used in the dense-panel bound. -/
theorem log_remainder (ρ c chat : ℝ) (hρ : 0 < ρ) (hc : ρ ≤ c)
    (hchat : ρ / 2 ≤ chat) :
    |(-Real.log chat + Real.log c) + (chat - c) / c| ≤
      2 * (chat - c) ^ 2 / ρ ^ 2 := by
  apply PathTriplet.log_remainder <;> assumption

/-- The observed-panel divergence is at most this binary bound after data processing. -/
theorem binary_gap_kl (L Δ : ℝ) (hL : 0 < L) (hΔ : 0 < Δ) :
    binaryKL (Real.exp (-L)) (Real.exp (-(L + Δ))) ≤ gapKLBound L Δ := by
  apply PathTriplet.binary_gap_kl <;> assumption

/-- The lower-bound rearrangement after KL tensorization and the testing argument. -/
theorem gap_rearrangement (n L Δ : ℝ) (hL : 0 < L) (hΔ : 0 < Δ)
    (hTesting : 1 / 2 ≤ n * gapKLBound L Δ) :
    (Real.exp (2 * L) - Real.exp (-2 * Δ)) / (2 * (1 - Real.exp (-Δ)) ^ 2) ≤ n := by
  apply PathTriplet.gap_rearrangement <;> assumption

end PathTripletChallenge

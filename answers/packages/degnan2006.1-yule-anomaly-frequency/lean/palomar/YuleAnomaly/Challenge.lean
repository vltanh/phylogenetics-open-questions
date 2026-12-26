import Mathlib

/-! Independent Palomar challenge. Intentional placeholders occur only here. -/
-- BEGIN SHARED DEFINITIONS
noncomputable section
namespace YuleAnomaly

def withinPairs : List ℝ → ℝ
  | [] => 0
  | x :: xs => x * (x - 1) / 2 + withinPairs xs

def crossPairs : List ℝ → ℝ
  | [] => 0
  | x :: xs => x * xs.sum + crossPairs xs

def productCounts (c : ℕ) (xs ys : List ℕ) : List ℕ :=
  xs.flatMap fun a => ys.map fun b => c * a * b

def squareMass : List ℕ → ℕ
  | [] => 0
  | x :: xs => x ^ 2 + squareMass xs

def maxCount : List ℕ → ℕ
  | [] => 0
  | x :: xs => max x (maxCount xs)

def goodMass (K : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => (if x ≤ K then x else 0) + goodMass K xs

/-- One entry per plane binary shape with `m` internal vertices. -/
def counts : ℕ → List ℕ
  | 0 => [1]
  | m + 1 => (List.finRange (m + 1)).flatMap fun k =>
      productCounts (Nat.choose m k.val) (counts k.val) (counts (m - k.val))
termination_by m => m
decreasing_by all_goals omega

def maxRankings (m : ℕ) : ℕ := maxCount (counts m)
def secondMass (m : ℕ) : ℕ := squareMass (counts m)

/-- The second-largest exponential order-statistic CDF, parametrized by survival. -/
def heightCDF (m : ℕ) (z : ℝ) : ℝ := (1 - z) ^ m * (1 + (m : ℝ) * z)

def lowerLog (rs : List ℝ) : ℝ := (rs.map fun r => 1 - r⁻¹).sum
def upperLog (rs : List ℝ) : ℝ := (rs.map fun r => r - 1).sum

end YuleAnomaly
-- END SHARED DEFINITIONS

namespace YuleAnomalyChallenge
open YuleAnomaly

theorem pair_budget (xs : List ℝ) :
    withinPairs xs + crossPairs xs = xs.sum * (xs.sum - 1) / 2 := by
  sorry

theorem crossPairs_mono {xs ys : List ℝ}
    (h : List.Forall₂ (fun x y => 0 ≤ x ∧ x ≤ y) xs ys) :
    0 ≤ xs.sum ∧ xs.sum ≤ ys.sum ∧ crossPairs xs ≤ crossPairs ys := by
  sorry

theorem density_envelope {R S D : ℝ} (h : R - S ≤ D) :
    Real.exp (-S) ≤ Real.exp D * Real.exp (-R) := by
  sorry

theorem logarithmic_certificate {B D Z a b p q : ℝ}
    (hZ : 0 < Z) (ha : 0 < a) (hb : 0 < b)
    (hp : p ≤ Real.exp D * a / Z) (hq : Real.exp (-B) * b / Z ≤ q)
    (gap : B + D < Real.log (b / a)) : p < q := by
  sorry

theorem rational_height_test {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : t < 1 - a / b) : t < Real.log (b / a) := by
  sorry

theorem counts_normalization (m : ℕ) : (counts m).sum = m.factorial := by
  sorry

theorem secondMass_recurrence (m : ℕ) :
    secondMass (m + 1) = ((List.finRange (m + 1)).map fun k =>
      (Nat.choose m k.val) ^ 2 * secondMass k.val * secondMass (m - k.val)).sum := by
  sorry

theorem maxRankings_recurrence (m : ℕ) :
    maxRankings (m + 1) = maxCount ((List.finRange (m + 1)).map fun k =>
      Nat.choose m k.val * maxRankings k.val * maxRankings (m - k.val)) := by
  sorry

theorem moment_certificate (K : ℕ) (xs : List ℕ) (v : ℝ) (f : ℕ → ℝ)
    (hK : 0 < K) (hS : 0 < xs.sum) (hv0 : 0 ≤ v)
    (hf : ∀ h ∈ xs, 0 ≤ f h) (hv : ∀ h ∈ xs, h ≤ K → v ≤ f h) :
    max 0 (1 - (((squareMass xs : ℝ) / xs.sum) - 1) / K) * v ≤
      (xs.map fun (h : ℕ) => (h : ℝ) * f h).sum / xs.sum := by
  sorry

theorem heightCDF_antitone (m : ℕ) :
    AntitoneOn (heightCDF m) (Set.Icc (0 : ℝ) 1) := by
  sorry

theorem certificate_rate_mono (m : ℕ) {t a b : ℝ} (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    heightCDF m (Real.exp (-a * t)) ≤ heightCDF m (Real.exp (-b * t)) := by
  sorry

theorem rational_cdf_identity (m : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    heightCDF m (1 / (1 + a)) = a ^ m * (a + (m : ℝ) + 1) / (1 + a) ^ (m + 1) := by
  sorry

theorem logarithm_factor_bounds (rs : List ℝ) (h : ∀ r ∈ rs, 0 < r) :
    lowerLog rs ≤ Real.log rs.prod ∧ Real.log rs.prod ≤ upperLog rs := by
  sorry

theorem exp_upper_rational {a : ℝ} (ha : 0 ≤ a) {J : ℕ} (hJ : 0 < J) :
    Real.exp (-a) ≤ ((1 + a / (J : ℝ)) ^ J)⁻¹ := by
  sorry

theorem exp_lower_rational {b : ℝ} (hb : 0 ≤ b) {J : ℕ} (hJ : 0 < J)
    (hbJ : b ≤ (J : ℝ)) : (1 - b / (J : ℝ)) ^ J ≤ Real.exp (-b) := by
  sorry

theorem survival_enclosure (m : ℕ) {l z u : ℝ}
    (hl : l ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hlz : l ≤ z) (hzu : z ≤ u) :
    heightCDF m u ≤ heightCDF m z ∧ heightCDF m z ≤ heightCDF m l := by
  sorry

end YuleAnomalyChallenge

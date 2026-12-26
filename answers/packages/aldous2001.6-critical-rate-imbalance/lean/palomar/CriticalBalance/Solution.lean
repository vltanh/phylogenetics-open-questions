import CriticalBalance.Core

namespace CriticalBalance

noncomputable section

open scoped BigOperators

theorem critical_birth_death («λ₀» μ : ℝ) (x : SpeciesType) :
    deathRate «λ₀» μ x = birthRate «λ₀» μ x .A + birthRate «λ₀» μ x .B := by
  cases x <;> simp [deathRate, birthRate]

theorem oldest_density_factor («λ₀» μ t r : ℝ) (i j : ℕ)
    («hλ» : 0 < «λ₀») (hμ : 0 < μ) (hr : 0 ≤ r) (hrt : r ≤ t)
    (hi : 1 ≤ i) (hj : 1 ≤ j) :
    oldestDensity «λ₀» μ t r i j =
      «λ₀» * Real.rpow (survivorProbability μ t) («λ₀» / μ) *
        weight («λ₀» / μ) (i - 1) * survivorProbability μ r ^ 2 * q μ r ^ (i + j - 2) := by
  sorry

theorem root_weight_integral («λ₀» μ t : ℝ) (n i : ℕ)
    («hλ» : 0 < «λ₀») (hμ : 0 < μ) (ht : 0 < t) (hi : 1 ≤ i) (hin : i < n) :
    rootWeight «λ₀» μ t n i =
      «λ₀» * Real.rpow (survivorProbability μ t) («λ₀» / μ) *
        weight («λ₀» / μ) (i - 1) * (q μ t ^ (n - 1) / (μ * ((n : ℝ) - 1))) := by
  sorry

theorem founder_root_split («λ₀» μ t : ℝ) (n i : ℕ)
    («hλ» : 0 < «λ₀») (hμ : 0 < μ) (ht : 0 < t) (hi : 1 ≤ i) (hin : i < n) :
    rootWeight «λ₀» μ t n i / (∑ j ∈ orientations n, rootWeight «λ₀» μ t n j) =
      splitMass («λ₀» / μ) n i := by
  sorry

theorem second_difference (ρ : ℝ) (k : ℕ) :
    weight ρ (k + 2) - 2 * weight ρ (k + 1) + weight ρ k =
      weight ρ k * direction ρ / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  sorry

theorem root_tails (ρ : ℝ) (n m : ℕ)
    (hρ : 0 < ρ) (hn : 4 ≤ n) (hm : 2 ≤ m) (hhalf : m ≤ n / 2) :
    (direction ρ ≠ 0 →
      (tailMass ρ n m - tailMass 1 n m) * direction ρ < 0) ∧
    (direction ρ = 0 → tailMass ρ n m = tailMass 1 n m) := by
  sorry

theorem shape_equality (ρ : ℝ) (s : Shape) (hρ : ρ = 1 ∨ ρ = 2) :
    founderShapeMass ρ s = yuleShapeMass s := by
  sorry

theorem yule_mean_recurrence : CollessRecurrence 1 yuleMean := by
  sorry

theorem colless_comparison (ρ : ℝ) (mean : ℕ → ℝ) (n : ℕ)
    (hρ : 0 < ρ) (hn : 4 ≤ n) (hmean : CollessRecurrence ρ mean) :
    (direction ρ ≠ 0 → 0 < (mean n - yuleMean n) * direction ρ) ∧
    (direction ρ = 0 → mean n = yuleMean n) := by
  sorry

/-- The strict comparisons survive conditioning only on size. The paper establishes
the quadratic loss bound from the first n + 1 waiting-time densities. -/
theorem extant_count_comparison (ρ K t₀ : ℝ) (mean : ℕ → ℝ) (n : ℕ)
    (loss : ℝ → ℝ) (otherTail : ℝ → ℕ → ℝ) (otherMean : ℝ → ℝ)
    (hρ : 0 < ρ) (hne : direction ρ ≠ 0) (hn : 4 ≤ n)
    (hmean : CollessRecurrence ρ mean) (hK : 0 ≤ K) (ht₀ : 0 < t₀)
    (hloss : ∀ t, 0 < t → t < t₀ → 0 ≤ loss t ∧ loss t ≤ 1 ∧ loss t ≤ K * t ^ 2)
    (htail : ∀ t m, 0 ≤ otherTail t m ∧ otherTail t m ≤ 1)
    (hother : ∀ t, 0 ≤ otherMean t ∧ otherMean t ≤ (n : ℝ) ^ 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t < δ →
      (∀ m, 2 ≤ m → m ≤ n / 2 →
        (mixedValue (loss t) (tailMass ρ n m) (otherTail t m) - tailMass 1 n m) *
          direction ρ < 0) ∧
      0 < (mixedValue (loss t) (mean n) (otherMean t) - yuleMean n) * direction ρ := by
  sorry

end

end CriticalBalance

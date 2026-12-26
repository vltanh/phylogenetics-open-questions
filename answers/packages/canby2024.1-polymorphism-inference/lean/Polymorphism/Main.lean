import Polymorphism.Definitions

open Filter

namespace Polymorphism

/-- The killed laws converge and the limiting similarity has the paper's strict clock gap. -/
theorem clock_similarity_gap (rates : Rates) (kind : Similarity) (height : ℝ)
    (hheight : 0 < height) :
    ∃ s : ℝ → ℝ,
      (∀ u, 0 ≤ u → u ≤ height →
        Tendsto (fun budget => truncatedScore rates kind budget height u)
          atTop (𝓝 (s u))) ∧
      (∀ u v, 0 ≤ u → u < v → v ≤ height → clockGap rates kind height u v ≤ s v - s u) := by
  sorry

/-- An entrywise error below half a true triple gap preserves the preferred pair. -/
theorem preserve_close_pairs {α : Type} (clean empirical : α → α → ℝ)
    (gap : ℝ) (herr : ∀ x y, x ≠ y → |empirical x y - clean x y| < gap / 2) :
    closePairsPreserved clean empirical gap := by
  intro x y z hxy hxz hyz h₁ h₂
  have e₁ := abs_lt.mp (herr x y hxy)
  have e₂ := abs_lt.mp (herr x z hxz)
  have e₃ := abs_lt.mp (herr y z hyz)
  constructor <;> linarith

/-- Entrywise likelihood loss after truncating the Poisson expansion. -/
theorem uniformization_tail {ι : Type} [Fintype ι] [DecidableEq ι]
    (q : Matrix ι ι ℝ) (r t : ℝ) (j : ℕ)
    (hq : stochasticGenerator q) (hr : 0 < r) (ht : 0 ≤ t)
    (hexit : ∀ i, -(q i i) ≤ r) (x y : ι) :
    0 ≤ transition q r t x y - transitionPartial q r t j x y ∧
      transition q r t x y - transitionPartial q r t j x y ≤ omittedMass (r * t) j := by
  sorry

/-- Optimizing approximate likelihoods on a finite mesh with a certified error. -/
theorem mesh_maximum {Θ : Type} (likelihood : Θ → ℝ) {k : ℕ}
    (point : Fin k → Θ) (computed : Fin k → ℝ) (best : Fin k) (ε : ℝ)
    (hmesh : ∀ θ, ∃ j, |likelihood θ - likelihood (point j)| ≤ ε / 4)
    (hnumeric : ∀ j, |likelihood (point j) - computed j| ≤ ε / 4)
    (hbest : ∀ j, computed j ≤ computed best) :
    ∀ θ, likelihood θ ≤ likelihood (point best) + ε := by
  intro θ
  obtain ⟨j, h⟩ := hmesh θ
  obtain ⟨_, hθ⟩ := abs_le.mp h
  obtain ⟨_, hj⟩ := abs_le.mp (hnumeric j)
  obtain ⟨hb, _⟩ := abs_le.mp (hnumeric best)
  linarith [hbest j]

/-- Inverse rescaling of rates and forward rescaling of durations preserve each transition. -/
theorem time_rate_symmetry {ι : Type} [Fintype ι] [DecidableEq ι]
    (q : Matrix ι ι ℝ) (r t a : ℝ) (ha : 0 < a) (x y : ι) :
    transition (a⁻¹ • q) (r / a) (a * t) x y = transition q r t x y := by
  sorry

/-- The contact kernel depends only on the product of its two parameters. -/
theorem susceptibility_symmetry (contact susceptibility r : ℝ) (hr : 0 < r) :
    contactTransmission (r * contact) (susceptibility / r) =
      contactTransmission contact susceptibility := by
  unfold contactTransmission
  field_simp
  <;> ring

end Polymorphism

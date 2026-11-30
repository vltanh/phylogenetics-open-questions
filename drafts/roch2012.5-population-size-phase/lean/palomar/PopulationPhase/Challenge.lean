import PopulationPhase.Defs

noncomputable section
open PopulationPhase
namespace PopulationPhaseChallenge

theorem plurality_bounds {q y : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hy : 0 ≤ y) (hyq : y ^ 2 = q) :
    2 * y / 3 ≤ plurality q ∧ plurality q ≤ 2 * y := by
  sorry

theorem plurality_boundary_lower {q u : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 16)
    (hu : 0 ≤ u) (huq : u ^ 2 = q) : 9 * u / 8 ≤ plurality q := by
  sorry

theorem low_rate_certificate {θ x : ℝ} (hθ : 0 < θ) (h2 : θ < 2)
    (hx : lowHorizon θ ≤ x) :
    mgf θ x (lowTilt θ) ≤ Real.exp (-θ * x / 2) / 3 ∧
      Real.exp (-θ * x / 2) / 3 < plurality (survival θ x) := by
  sorry

theorem low_rate_phase {θ x : ℝ} (hθ : 0 < θ) (h2 : θ < 2)
    (hx : lowHorizon θ ≤ x) :
    pluralityExponent θ x < steacExponent θ x := by
  sorry

theorem high_rate_certificate {θ x z : ℝ} (hθ : 2 < θ)
    (hx : highHorizon θ ≤ x) (hz : Tilt z) :
    plurality (survival θ x) ≤ Real.exp (-x) / 8 ∧
      15 * Real.exp (-x) / 32 ≤ mgf θ x z := by
  sorry

theorem high_rate_phase {θ x : ℝ} (hθ : 2 < θ)
    (hx : highHorizon θ ≤ x) :
    steacExponent θ x < pluralityExponent θ x := by
  sorry

theorem boundary_certificate {x : ℝ} (hx : 64 ≤ x) :
    mgf 2 x (boundaryTilt x) < 35 * Real.exp (-x) / 32 ∧
      9 * Real.exp (-x) / 8 ≤ plurality (survival 2 x) := by
  sorry

theorem boundary_phase {x : ℝ} (hx : 64 ≤ x) :
    pluralityExponent 2 x < steacExponent 2 x := by
  sorry

theorem eventual_population_phase {θ : ℝ} (hθ : 0 < θ) :
    ∃ H : ℝ, 0 < H ∧ ∀ x : ℝ, H ≤ x →
      (pluralityExponent θ x < steacExponent θ x ↔ θ ≤ 2) := by
  sorry

theorem interior_winning_witness :
    pluralityExponent (201 / 100) 8 < steacExponent (201 / 100) 8 := by
  sorry

theorem fixed_population_ranking_reversal :
    pluralityExponent (201 / 100) 8 < steacExponent (201 / 100) 8 ∧
      ∃ H : ℝ, 8 < H ∧ ∀ x : ℝ, H ≤ x →
        steacExponent (201 / 100) x < pluralityExponent (201 / 100) x := by
  sorry

end PopulationPhaseChallenge

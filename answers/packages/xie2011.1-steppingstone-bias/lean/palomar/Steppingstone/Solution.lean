import Steppingstone.Main

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set

namespace SteppingstoneChallenge
open Steppingstone

theorem logCost_bounds {m : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (y : Samples m) :
    δ * sampleMinimum y ≤ logCost δ y ∧
      logCost δ y ≤ δ * sampleMinimum y + Real.log (m + 1) := by
  exact Steppingstone.logCost_bounds hδ y

theorem minimum_tail_identity (ν : Measure ℝ≥0) [IsFiniteMeasure ν] (m : ℕ) :
    (∫⁻ y : Samples m, ENNReal.ofReal (sampleMinimum y)
      ∂Measure.pi (fun _ : Fin (m + 1) => ν)) = tailIntegral ν m := by
  exact Steppingstone.minimum_tail_identity ν m

theorem finite_log_bias_iff_tail (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (logCost δ) (Measure.pi (fun _ : Fin (m + 1) => ν)) ↔
      tailIntegral ν m ≠ ∞ := by
  exact Steppingstone.finite_log_bias_iff_tail ν m hδ

theorem integrable_loss_at_positive_temperature (ν : Measure ℝ≥0)
    [IsProbabilityMeasure ν] {β : ℝ} (hβ : 0 < β) :
    Integrable (fun y : ℝ≥0 => (y : ℝ)) (powerLaw ν β) := by
  exact Steppingstone.integrable_loss_at_positive_temperature ν hβ

theorem positive_temperature_finite (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (m : ℕ) {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) :
    Integrable (logCost δ)
      (Measure.pi (fun _ : Fin (m + 1) => powerLaw ν β)) := by
  exact Steppingstone.positive_temperature_finite ν m hβ hδ

theorem whole_ladder_finite_iff {ι : Type*} [Fintype ι]
    (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (m : ℕ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (β δ : ι → ℝ) (samples : ι → ℕ)
    (hβ : ∀ i, 0 < β i) (hδ : ∀ i, 0 < δ i) :
    stageCost ν 0 δ₀ m + ∑ i, stageCost ν (β i) (δ i) (samples i) ≠ ∞ ↔
      tailIntegral ν m ≠ ∞ := by
  exact Steppingstone.whole_ladder_finite_iff ν m hδ₀ β δ samples hβ hδ

theorem finiteGap_nonneg (m : ℕ) {q lo hi : ℝ}
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hlo : 0 < lo) (hhi : 0 < hi) :
    0 ≤ finiteGap m q lo hi := by
  exact Steppingstone.finiteGap_nonneg m hq₀ hq₁ hlo hhi

theorem prior_stage_lower_bound (m : ℕ) {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 ≤ R) :
    (1 / 2 : ℝ) ^ (m + 1) * δ * R - Real.log 2 ≤
      finiteGap m (1 / 2) (Real.exp (-δ * R)) 1 := by
  exact Steppingstone.prior_stage_lower_bound m hδ hR

theorem pathGap_eq_bias (β R : ℝ) (steps : List Rung) :
    pathGap β R steps = logNormalizer (β + totalIncrement steps) R -
      logNormalizer β R - expectedLogPath β R steps := by
  exact Steppingstone.pathGap_eq_bias β R steps

theorem ladder_lower_bound (m : ℕ) (rest : List Rung) {δ R : ℝ}
    (hδ : 0 ≤ δ) (hR : 0 ≤ R) :
    (1 / 2 : ℝ) ^ (m + 1) * δ * R - Real.log 2 ≤
      pathGap 0 R ((δ, m) :: rest) := by
  exact Steppingstone.ladder_lower_bound m rest hδ hR

theorem no_uniform_finite_ladder (m : ℕ) (rest : List Rung) {δ : ℝ}
    (hδ : 0 < δ) (B : ℝ) :
    ∃ R : ℝ, 0 < R ∧ B < pathGap 0 R ((δ, m) :: rest) := by
  exact Steppingstone.no_uniform_finite_ladder m rest hδ B

theorem quartet_likelihood_formula (t : ℝ) :
    quartetLikelihood t = (1 - (1 - 2 * t) ^ 4) / 16 := by
  exact Steppingstone.quartet_likelihood_formula t

theorem quartet_reference_value : quartetLikelihood (1 / 4) = 15 / 256 := by
  exact Steppingstone.quartet_reference_value

theorem quartet_inverse {z : ℝ} (hz₀ : 0 < z) (hz₁ : z ≤ 1) :
    0 < quartetParameter z ∧ quartetParameter z ≤ 1 / 4 ∧
      quartetLikelihood (quartetParameter z) = (15 / 256 : ℝ) * z := by
  exact Steppingstone.quartet_inverse hz₀ hz₁

theorem quartet_at_R {R : ℝ} (hR : 0 ≤ R) :
    0 < quartetAtR R ∧ quartetAtR R ≤ 1 / 4 ∧
      quartetLikelihood (quartetAtR R) / quartetLikelihood (1 / 4) = Real.exp (-R) := by
  exact Steppingstone.quartet_at_R hR

theorem quartet_unbounded_bias (m : ℕ) (rest : List Rung) {δ : ℝ}
    (hδ : 0 < δ) (_hsteps : ∀ s ∈ rest, 0 < s.1)
    (_hsum : δ + totalIncrement rest = 1) (B : ℝ) :
    ∃ R t : ℝ, 0 < R ∧ 0 < t ∧ t ≤ 1 / 4 ∧
      quartetLikelihood t / quartetLikelihood (1 / 4) = Real.exp (-R) ∧
      B < pathGap 0 R ((δ, m) :: rest) := by
  exact Steppingstone.quartet_unbounded_bias m rest hδ _hsteps _hsum B

end SteppingstoneChallenge

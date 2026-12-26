import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Tilted

-- BEGIN SHARED DEFINITIONS
open scoped BigOperators ENNReal NNReal
open MeasureTheory Set

namespace Steppingstone

abbrev Samples (m : ℕ) := Fin (m + 1) → ℝ≥0

noncomputable def sampleMinimum {m : ℕ} (y : Samples m) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => (y i : ℝ))

noncomputable def sampleWeight {m : ℕ} (δ : ℝ) (y : Samples m) : ℝ :=
  (∑ i, Real.exp (-δ * (y i : ℝ))) / (m + 1)

noncomputable def logCost {m : ℕ} (δ : ℝ) (y : Samples m) : ℝ :=
  -Real.log (sampleWeight δ y)

noncomputable def survival (ν : Measure ℝ≥0) (t : ℝ) : ℝ≥0∞ :=
  ν {y : ℝ≥0 | t < (y : ℝ)}

noncomputable def tailIntegral (ν : Measure ℝ≥0) (m : ℕ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), survival ν t ^ (m + 1)

noncomputable def powerLaw (ν : Measure ℝ≥0) (β : ℝ) : Measure ℝ≥0 :=
  ν.tilted (fun y => -β * (y : ℝ))

noncomputable def stageCost (ν : Measure ℝ≥0) (β δ : ℝ) (m : ℕ) : ℝ≥0∞ :=
  ∫⁻ y : Samples m, ENNReal.ofReal (logCost δ y)
    ∂Measure.pi (fun _ : Fin (m + 1) => powerLaw ν β)

/-- Expectation of `f` on the complete ordered sample of `n` iid Boolean draws.
`true` has probability `q`. -/
noncomputable def boolExpectation (n : ℕ) (q : ℝ) (f : List Bool → ℝ) : ℝ :=
  match n with
  | 0 => f []
  | n + 1 => (1 - q) * boolExpectation n q (fun xs => f (false :: xs)) +
      q * boolExpectation n q (fun xs => f (true :: xs))

def bitWeight (lo hi : ℝ) (b : Bool) : ℝ := if b then hi else lo

noncomputable def sampleRatio (lo hi : ℝ) (xs : List Bool) : ℝ :=
  (xs.map (bitWeight lo hi)).sum / xs.length

def ratioMean (q lo hi : ℝ) : ℝ := (1 - q) * lo + q * hi

noncomputable def finiteGap (m : ℕ) (q lo hi : ℝ) : ℝ :=
  Real.log (ratioMean q lo hi) -
    boolExpectation (m + 1) q (fun xs => Real.log (sampleRatio lo hi xs))

noncomputable def highProbability (β R : ℝ) : ℝ :=
  1 / (1 + Real.exp (-β * R))

noncomputable def logNormalizer (β R : ℝ) : ℝ :=
  Real.log ((1 + Real.exp (-β * R)) / 2)

/-- A rung consists of its positive inverse-temperature increment and a
sample count minus one. -/
abbrev Rung := ℝ × ℕ

def totalIncrement (steps : List Rung) : ℝ := (steps.map Prod.fst).sum

noncomputable def expectedLogPath (β R : ℝ) (steps : List Rung) : ℝ :=
  match steps with
  | [] => 0
  | (δ, m) :: rest =>
      boolExpectation (m + 1) (highProbability β R)
        (fun xs => Real.log (sampleRatio (Real.exp (-δ * R)) 1 xs)) +
      expectedLogPath (β + δ) R rest

noncomputable def pathGap (β R : ℝ) (steps : List Rung) : ℝ :=
  match steps with
  | [] => 0
  | (δ, m) :: rest =>
      finiteGap m (highProbability β R) (Real.exp (-δ * R)) 1 +
      pathGap (β + δ) R rest

def transition (t : ℝ) (a b : Bool) : ℝ := if a = b then 1 - t else t

/-- Ordinary CFN root sum on the quartet 12|34 and singleton pattern 1000.
The two internal states are both summed out. -/
noncomputable def quartetLikelihood (t : ℝ) : ℝ :=
  ∑ r : Bool, ∑ s : Bool,
    (1 / 2 : ℝ) * transition t r true * transition t r false *
      transition t r s * transition t s false * transition t s false

noncomputable def quartetParameter (z : ℝ) : ℝ :=
  (1 - Real.sqrt (Real.sqrt (1 - (15 / 16 : ℝ) * z))) / 2

noncomputable def quartetAtR (R : ℝ) : ℝ := quartetParameter (Real.exp (-R))

end Steppingstone
-- END SHARED DEFINITIONS

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set

namespace SteppingstoneChallenge
open Steppingstone

theorem logCost_bounds {m : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (y : Samples m) :
    δ * sampleMinimum y ≤ logCost δ y ∧
      logCost δ y ≤ δ * sampleMinimum y + Real.log (m + 1) := by
  sorry

theorem minimum_tail_identity (ν : Measure ℝ≥0) [IsFiniteMeasure ν] (m : ℕ) :
    (∫⁻ y : Samples m, ENNReal.ofReal (sampleMinimum y)
      ∂Measure.pi (fun _ : Fin (m + 1) => ν)) = tailIntegral ν m := by
  sorry

theorem finite_log_bias_iff_tail (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (logCost δ) (Measure.pi (fun _ : Fin (m + 1) => ν)) ↔
      tailIntegral ν m ≠ ∞ := by
  sorry

theorem integrable_loss_at_positive_temperature (ν : Measure ℝ≥0)
    [IsProbabilityMeasure ν] {β : ℝ} (hβ : 0 < β) :
    Integrable (fun y : ℝ≥0 => (y : ℝ)) (powerLaw ν β) := by
  sorry

theorem positive_temperature_finite (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (m : ℕ) {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) :
    Integrable (logCost δ)
      (Measure.pi (fun _ : Fin (m + 1) => powerLaw ν β)) := by
  sorry

theorem whole_ladder_finite_iff {ι : Type*} [Fintype ι]
    (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (m : ℕ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (β δ : ι → ℝ) (samples : ι → ℕ)
    (hβ : ∀ i, 0 < β i) (hδ : ∀ i, 0 < δ i) :
    stageCost ν 0 δ₀ m + ∑ i, stageCost ν (β i) (δ i) (samples i) ≠ ∞ ↔
      tailIntegral ν m ≠ ∞ := by
  sorry

theorem finiteGap_nonneg (m : ℕ) {q lo hi : ℝ}
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hlo : 0 < lo) (hhi : 0 < hi) :
    0 ≤ finiteGap m q lo hi := by
  sorry

theorem prior_stage_lower_bound (m : ℕ) {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 ≤ R) :
    (1 / 2 : ℝ) ^ (m + 1) * δ * R - Real.log 2 ≤
      finiteGap m (1 / 2) (Real.exp (-δ * R)) 1 := by
  sorry

theorem pathGap_eq_bias (β R : ℝ) (steps : List Rung) :
    pathGap β R steps = logNormalizer (β + totalIncrement steps) R -
      logNormalizer β R - expectedLogPath β R steps := by
  sorry

theorem ladder_lower_bound (m : ℕ) (rest : List Rung) {δ R : ℝ}
    (hδ : 0 ≤ δ) (hR : 0 ≤ R) :
    (1 / 2 : ℝ) ^ (m + 1) * δ * R - Real.log 2 ≤
      pathGap 0 R ((δ, m) :: rest) := by
  sorry

theorem no_uniform_finite_ladder (m : ℕ) (rest : List Rung) {δ : ℝ}
    (hδ : 0 < δ) (B : ℝ) :
    ∃ R : ℝ, 0 < R ∧ B < pathGap 0 R ((δ, m) :: rest) := by
  sorry

theorem quartet_likelihood_formula (t : ℝ) :
    quartetLikelihood t = (1 - (1 - 2 * t) ^ 4) / 16 := by
  sorry

theorem quartet_reference_value : quartetLikelihood (1 / 4) = 15 / 256 := by
  sorry

theorem quartet_inverse {z : ℝ} (hz₀ : 0 < z) (hz₁ : z ≤ 1) :
    0 < quartetParameter z ∧ quartetParameter z ≤ 1 / 4 ∧
      quartetLikelihood (quartetParameter z) = (15 / 256 : ℝ) * z := by
  sorry

theorem quartet_at_R {R : ℝ} (hR : 0 ≤ R) :
    0 < quartetAtR R ∧ quartetAtR R ≤ 1 / 4 ∧
      quartetLikelihood (quartetAtR R) / quartetLikelihood (1 / 4) = Real.exp (-R) := by
  sorry

theorem quartet_unbounded_bias (m : ℕ) (rest : List Rung) {δ : ℝ}
    (hδ : 0 < δ) (_hsteps : ∀ s ∈ rest, 0 < s.1)
    (_hsum : δ + totalIncrement rest = 1) (B : ℝ) :
    ∃ R t : ℝ, 0 < R ∧ 0 < t ∧ t ≤ 1 / 4 ∧
      quartetLikelihood t / quartetLikelihood (1 / 4) = Real.exp (-R) ∧
      B < pathGap 0 R ((δ, m) :: rest) := by
  sorry

end SteppingstoneChallenge

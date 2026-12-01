import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Tilted

/-!
Definitions for finite-sample logarithmic steppingstone error.

The measure-theoretic model uses the prior law of the nonnegative quantity
`Y = -log (L / C)`, where `0 < L ≤ C`.  A sample size is `m + 1`.
The separate finite model is an explicit recursion over all Boolean samples;
it is not a sampler-oracle assumption.
-/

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

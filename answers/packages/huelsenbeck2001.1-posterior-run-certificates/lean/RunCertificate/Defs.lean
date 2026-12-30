import Mathlib

open scoped BigOperators ENNReal
open MeasureTheory

namespace RunCertificate

noncomputable def evidence {X : Type} [MeasurableSpace X]
    (proposal : Measure X) (w : X → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, w x ∂proposal

noncomputable def posterior {X : Type} [MeasurableSpace X]
    (proposal : Measure X) (w : X → ℝ≥0∞) : Measure X :=
  (evidence proposal w)⁻¹ • proposal.withDensity w

/-- Integrating the shared uniform threshold gives this per-iteration submeasure. -/
noncomputable def markLaw {X : Type} [MeasurableSpace X]
    (proposal : Measure X) (w : X → ℝ≥0∞) (W ρ : ℝ≥0∞) : Measure X :=
  ρ • proposal.withDensity (fun x => w x / W)

def markCount {Ω X : Type} (step : ℕ → Ω → Option X) (n : ℕ) (ω : Ω) : ℕ :=
  ((Finset.range n).filter (fun i => (step i ω).isSome)).card

def labelledOutcome {X : Type} (outcome : Option X) (tag : Option (Set X)) : Prop :=
  match tag with
  | none => outcome = none
  | some A => ∃ x ∈ A, outcome = some x

def tagMeasurable {X : Type} [MeasurableSpace X] (tag : Option (Set X)) : Prop :=
  match tag with
  | none => True
  | some A => MeasurableSet A

noncomputable def tagMass {X : Type} [MeasurableSpace X]
    (π : Measure X) (α : ℝ≥0∞) (tag : Option (Set X)) : ℝ≥0∞ :=
  match tag with
  | none => 1 - α
  | some A => α * π A

/-- Independent proposal/mark steps with the one-step law from markLaw. -/
def MarkStepLaw {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) (π : Measure X) (α : ℝ≥0∞) (step : ℕ → Ω → Option X) : Prop :=
  (∀ n A, tagMeasurable A → MeasurableSet {ω | labelledOutcome (step n ω) A}) ∧
  ∀ (n : ℕ) (A : Fin n → Option (Set X)), (∀ i, tagMeasurable (A i)) →
    μ {ω | ∀ i : Fin n, labelledOutcome (step i.val ω) (A i)} =
      ∏ i : Fin n, tagMass π α (A i)

noncomputable def markIndex {Ω X : Type} (step : ℕ → Ω → Option X)
    (k : ℕ) (ω : Ω) : ℕ :=
  sInf {n | k + 1 ≤ markCount step n ω}

noncomputable def markedDraw {Ω X : Type} (step : ℕ → Ω → Option X)
    (fallback : X) (k : ℕ) (ω : Ω) : X :=
  (step (markIndex step k ω - 1) ω).getD fallback

def IID {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) (π : Measure X) (Y : ℕ → Ω → X) : Prop :=
  (∀ n, Measurable (Y n)) ∧
  (∀ n, Measure.map (Y n) μ = π) ∧
  ∀ (n : ℕ) (A : Fin n → Set X), (∀ i, MeasurableSet (A i)) →
    μ {ω | ∀ i : Fin n, Y i.val ω ∈ A i} = ∏ i : Fin n, π (A i)

noncomputable def optimalCap {G : Type} [Fintype G] (p B : G → ℝ) : ℝ :=
  ∑ i, p i * B i

noncomputable def groupProposal {G : Type} [Fintype G] (p B : G → ℝ) (i : G) : ℝ :=
  p i * B i / optimalCap p B

def checkpoint (j : ℕ) : ℕ := 2 ^ j

noncomputable def exponent (K : ℕ) (δ : ℝ) (j : ℕ) : ℕ :=
  sInf {b : ℕ | 2 * (K : ℝ) * ((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ) / δ ≤ (2 : ℝ) ^ b}

noncomputable def radius (K : ℕ) (δ : ℝ) (j : ℕ) : ℝ :=
  Real.sqrt ((exponent K δ j : ℝ) / (2 * (checkpoint j : ℝ)))

noncomputable def markedFrequency {Ω X : Type} (Y : ℕ → Ω → X)
    (A : Set X) (j : ℕ) (ω : Ω) : ℝ := by
  classical
  exact (∑ t : Fin (checkpoint j), if Y t.val ω ∈ A then (1 : ℝ) else 0) /
    (checkpoint j : ℝ)

noncomputable def modeTarget (q : ℝ) (x : Fin 3) : ℝ :=
  if x = 2 then q else (1 - q) / 2

noncomputable def modeKernel (q η : ℝ) (x y : Fin 3) : ℝ :=
  if x = 2 then
    if y = 2 then 1 - (1 - q) * η / q else (1 - q) * η / (2 * q)
  else
    if y = 2 then η else (1 - η) / 2

noncomputable def runMass {n : ℕ} (q η : ℝ) (start : Fin 3)
    (trace : Fin n → Fin 3) : ℝ :=
  ∏ j : Fin n, modeKernel q η
    (if h : j.val = 0 then start else trace ⟨j.val - 1, by omega⟩) (trace j)

noncomputable def experimentMass {k n : ℕ} (q η : ℝ) (starts : Fin k → Fin 3)
    (trace : Fin k → Fin n → Fin 3) : ℝ :=
  ∏ i : Fin k, runMass q η (starts i) (trace i)

end RunCertificate

module

public import Mathlib

@[expose] public section

open scoped BigOperators
open MeasureTheory
noncomputable section
attribute [local instance] Classical.propDecidable

namespace RegenerativeInvariants

-- BEGIN SHARED DEFINITIONS
variable {S Ω : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace Ω]

abbrev Transition (S : Type*) := S → S → ℝ
abbrev Tour (S : Type*) := List S
abbrev Form (S : Type*) (d : ℕ) := (Fin d → S) → ℝ

def stochastic (P : Transition S) : Prop :=
  (∀ s t, 0 ≤ P s t) ∧ ∀ s, (∑ t, P s t) = 1

def isLaw (p : S → ℝ) : Prop := (∀ s, 0 ≤ p s) ∧ (∑ s, p s) = 1

def stationary (P : Transition S) (p : S → ℝ) : Prop :=
  isLaw p ∧ ∀ t, (∑ s, p s * P s t) = p t

def walkWeight (P : Transition S) (a : S) : List S → ℝ
  | [] => 1
  | b :: path => P a b * walkWeight P b path

def irreducible (P : Transition S) : Prop :=
  ∀ s t, ∃ tail : List S, tail.getLast? = some t ∧ 0 < walkWeight P s tail

-- A tour word contains the next states through the terminating anchor, but
-- excludes the initial anchor. The occupation vector agrees with either convention.
def firstReturn (a : S) (tour : Tour S) : Prop :=
  tour.getLast? = some a ∧ a ∉ tour.dropLast

def tourMass (P : Transition S) (a : S) (tour : Tour S) : ℝ :=
  if firstReturn a tour then walkWeight P a tour else 0

def occupation (tour : Tour S) (s : S) : ℝ := (tour.count s : ℝ)

def evaluate {d : ℕ} (c : Form S d) (p : S → ℝ) : ℝ :=
  ∑ w : Fin d → S, c w * ∏ i : Fin d, p (w i)

def groupScore {d : ℕ} (c : Form S d) (tours : Fin d → Tour S) : ℝ :=
  ∑ w : Fin d → S, c w * ∏ i : Fin d, occupation (tours i) (w i)

def groupLength {d : ℕ} (tours : Fin d → Tour S) : ℝ :=
  ∏ i : Fin d, ((tours i).length : ℝ)

def groupMass {d : ℕ} (P : Transition S) (a : S) (tours : Fin d → Tour S) : ℝ :=
  ∏ i : Fin d, tourMass P a (tours i)

def finitePathLaw (μ : Measure Ω) (X : Ω → ℕ → S)
    (P : Transition S) (p : S → ℝ) : Prop :=
  ∀ a tail, μ.real {ω | X ω 0 = a ∧
    ∀ i : Fin tail.length, X ω (i.val + 1) = tail.get i} = p a * walkWeight P a tail

def validReturns (X : Ω → ℕ → S) (anchor : S) (hits : Ω → ℕ → ℕ) (ω : Ω) : Prop :=
  X ω (hits ω 0) = anchor ∧
  (∀ i < hits ω 0, X ω i ≠ anchor) ∧
  ∀ j, hits ω j < hits ω (j + 1) ∧ X ω (hits ω (j + 1)) = anchor ∧
    ∀ i, hits ω j < i → i < hits ω (j + 1) → X ω i ≠ anchor

def tourAt (X : Ω → ℕ → S) (hits : Ω → ℕ → ℕ) (ω : Ω) (j : ℕ) : Tour S :=
  (List.range (hits ω (j + 1) - hits ω j)).map fun i => X ω (hits ω j + i + 1)

def batches {d : ℕ} (X : Ω → ℕ → S) (hits : Ω → ℕ → ℕ)
    (ω : Ω) (j : ℕ) (i : Fin d) : Tour S :=
  tourAt X hits ω (j * d + i.val)

def iidTours (μ : Measure Ω) (tours : Ω → ℕ → Tour S)
    (P : Transition S) (a : S) : Prop :=
  ∀ m (paths : Fin m → Tour S),
    μ.real {ω | ∀ i : Fin m, tours ω i.val = paths i} =
      ∏ i : Fin m, tourMass P a (paths i)

def sampleMean (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ j ∈ Finset.range n, f j) / n

def sampleSD (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (sampleMean (fun j => (f j - sampleMean f n)^2) n)

def studentized (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (n : ℝ) * sampleMean f n / sampleSD f n

def normalCDF (z : ℝ) : ℝ :=
  ∫ x : ℝ in Set.Iic z, Real.exp (-(x^2)/2) / Real.sqrt (2 * Real.pi)

def horizonReject (completed required : ℕ) (rejectAtCompletion : Prop) : Prop :=
  required ≤ completed ∧ rejectAtCompletion
-- END SHARED DEFINITIONS

end RegenerativeInvariants

module

public import Mathlib

@[expose] public section

open scoped BigOperators
open MeasureTheory
noncomputable section
attribute [local instance] Classical.propDecidable

namespace RegenerativeInvariantsChallenge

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

variable {S Ω : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace Ω]
theorem cycle_moments (P : Transition S) (a : S) (p : S → ℝ)
    (hP : stochastic P) (hI : irreducible P) (hp : stationary P p) :
    0 < p a ∧ (∑' t : Tour S, tourMass P a t) = 1 ∧
      (∀ k : ℕ, Summable (fun t : Tour S => tourMass P a t * (t.length : ℝ)^k)) ∧
      (∀ s, (∑' t : Tour S, tourMass P a t * occupation t s) = p s / p a) ∧
      (∑' t : Tour S, tourMass P a t * t.length) = 1 / p a := by
  sorry

theorem regenerative_law (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℕ → S) (P : Transition S) (q : S → ℝ) (a : S)
    (hP : stochastic P) (hI : irreducible P) (hq : isLaw q)
    (hX : ∀ n s, MeasurableSet {ω | X ω n = s})
    (hLaw : finitePathLaw μ X P q) :
    ∃ hits : Ω → ℕ → ℕ, (∀ᵐ ω ∂μ, validReturns X a hits ω) ∧
      iidTours μ (fun ω j => tourAt X hits ω j) P a ∧
      ∀ j t, MeasurableSet {ω | tourAt X hits ω j = t} := by
  sorry

theorem group_expectations (P : Transition S) (a : S) (p : S → ℝ)
    (hP : stochastic P) (hI : irreducible P) (hp : stationary P p)
    (d : ℕ) (hd : 0 < d) (c : Form S d) :
    (∑' g : Fin d → Tour S, groupMass P a g * groupScore c g) =
      (p a)⁻¹ ^ d * evaluate c p ∧
    (∑' g : Fin d → Tour S, groupMass P a g * groupLength g) = (p a)⁻¹ ^ d ∧
    Summable (fun g : Fin d → Tour S => groupMass P a g * (groupScore c g)^2) ∧
    Summable (fun g : Fin d → Tour S => groupMass P a g * (groupLength g)^2) := by
  sorry

theorem inference (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Transition S) (a : S) (p : S → ℝ) (d : ℕ) (c : Form S d)
    (X : Ω → ℕ → S) (hits : Ω → ℕ → ℕ)
    (hP : stochastic P) (hI : irreducible P) (hp : stationary P p) (hd : 0 < d)
    (hh : ∀ᵐ ω ∂μ, validReturns X a hits ω)
    (hTours : iidTours μ (fun ω j => tourAt X hits ω j) P a)
    (hMeas : ∀ j t, MeasurableSet {ω | tourAt X hits ω j = t}) :
    let U ω j := groupScore c (batches X hits ω j)
    let V ω j := groupLength (batches (d := d) X hits ω j)
    let σsq := ∫ ω, (U ω 0 - (p a)⁻¹ ^ d * evaluate c p)^2 ∂μ
    (∀ n > 0, (∫ ω, sampleMean (U ω) n ∂μ) = (p a)⁻¹ ^ d * evaluate c p) ∧
    (∀ᵐ ω ∂μ, Filter.Tendsto (fun n => sampleMean (U ω) n / sampleMean (V ω) n)
      Filter.atTop (nhds (evaluate c p))) ∧
    (0 < σsq → evaluate c p = 0 → ∀ z : ℝ,
      Filter.Tendsto (fun n => μ.real {ω | studentized (U ω) n ≤ z})
        Filter.atTop (nhds (normalCDF z))) ∧
    (0 < σsq → evaluate c p ≠ 0 → ∀ z : ℝ,
      Filter.Tendsto (fun n => μ.real {ω | z < |studentized (U ω) n|})
        Filter.atTop (nhds 1)) := by
  sorry

theorem fixed_horizon (completed required : ℕ) (rejectAtCompletion : Prop) :
    horizonReject completed required rejectAtCompletion → rejectAtCompletion := by
  sorry

theorem example_moments :
    let first : ℝ := 1 / 4
    let second : ℝ := 1 / 2
    let μ := first / second
    let ν := first * (2 - second) / second ^ 2
    let p0 := second / (first + second)
    let p1 := first / (first + second)
    (p0 - 2*p1)^2 = 0 ∧ (1 - 2*μ)^2 = 0 ∧
      (1 - 4*μ + 4*ν)^2 = 25 ∧
      p0*(1-first) + (p0*first + p1*second)/4 + 4*p1*(1-second) = 5/4 := by
  sorry

end RegenerativeInvariantsChallenge

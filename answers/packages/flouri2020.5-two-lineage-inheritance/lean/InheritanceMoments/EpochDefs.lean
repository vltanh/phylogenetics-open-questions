module

public import InheritanceMoments.Defs
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
namespace InheritanceMoments

noncomputable section

open MeasureTheory ProbabilityTheory

abbrev Modes := List (ℝ × ℝ)

def evaluate (z : Modes) (t : ℝ) : ℝ :=
  (z.map fun a => a.2 * Real.exp (-a.1*t)).sum

def liftMode (L r : ℝ) (a : ℝ × ℝ) : Modes :=
  let k := r * a.2 / (L - a.1)
  [(a.1, k), (L, -k)]

def waitIntegral (L t : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, Real.exp (-L*u) * f (t-u)

/-- A state has total loss rate, a continuation beyond the older boundary,
and the possible next mergers with their individual rates. -/
structure Epoch (S : Type*) where
  loss : S → ℝ
  boundary : S → ℝ
  jumps : S → List (ℝ × S)

def firstMerger {S : Type*} (E : Epoch S) : ℕ → S → ℝ → ℝ
  | 0, s, t => E.boundary s * Real.exp (-E.loss s*t)
  | n+1, s, t => E.boundary s * Real.exp (-E.loss s*t) +
      ((E.jumps s).map fun e => e.1 * waitIntegral (E.loss s) t (firstMerger E n e.2)).sum

def spectrum {S : Type*} (E : Epoch S) : ℕ → S → Modes
  | 0, s => [(E.loss s, E.boundary s)]
  | n+1, s => (E.loss s, E.boundary s) :: (E.jumps s).flatMap
      (fun e => (spectrum E n e.2).flatMap (liftMode (E.loss s) e.1))

def descending {S : Type*} (E : Epoch S) : Prop :=
  ∀ s e, e ∈ E.jumps s → E.loss e.2 < E.loss s

end

end InheritanceMoments

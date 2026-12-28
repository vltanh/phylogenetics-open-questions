module

public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Dual

set_option autoImplicit false

@[expose] public section

open scoped BigOperators
open MeasureTheory

namespace ReticulationMoments

abbrev Probability := Set.Icc (0 : ℝ) 1
abbrev Point (R : Type) := R → Probability
abbrev Law (R : Type) := ProbabilityMeasure (Point R)

structure Model (R I : Type) (X : I → Type) where
  scope : I → Finset R
  emission : (i : I) → X i → ((r : R) → r ∈ scope i → Bool) → ℝ

section

variable {R I : Type} {X : I → Type}
variable [Fintype R] [Fintype I] [DecidableEq R] [∀ i, Fintype (X i)]

abbrev Switching (model : Model R I X) (i : I) :=
  (r : R) → r ∈ model.scope i → Bool

noncomputable section

def degree (model : Model R I X) (r : R) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => r ∈ model.scope i)).card

def normalized (model : Model R I X) : Prop :=
  ∀ (i : I) (s : Switching model i),
    (∀ x, 0 ≤ model.emission i x s) ∧ ∑ x : X i, model.emission i x s = 1

def hasLeftInverse (model : Model R I X) : Prop := by
  classical
  exact ∀ i, ∃ left : Switching model i → X i → ℝ, ∀ (s t : Switching model i),
    ∑ x : X i, left s x * model.emission i x t = if s = t then 1 else 0

def bernoulli (g : ℝ) (choice : Bool) : ℝ :=
  if choice then g else 1 - g

def siteFactor (model : Model R I X) (i : I) (x : X i) (g : Point R) : ℝ := by
  classical
  exact ∑ s : Switching model i, model.emission i x s *
    ∏ r : {r : R // r ∈ model.scope i}, bernoulli (g r.val : ℝ) (s r.val r.property)

def observation (model : Model R I X) (x : (i : I) → X i) (g : Point R) : ℝ :=
  ∏ i : I, siteFactor model i (x i) g

def observedLaw (model : Model R I X) (μ : Law R) (x : (i : I) → X i) : ℝ :=
  ∫ g, observation model x g ∂(μ : Measure (Point R))

def moment (μ : Law R) (a : R → ℕ) : ℝ :=
  ∫ g, (∏ r : R, (g r : ℝ) ^ a r) ∂(μ : Measure (Point R))

def marginalMoment (ν : ProbabilityMeasure Probability) (k : ℕ) : ℝ :=
  ∫ g, (g : ℝ)^k ∂(ν : Measure Probability)

def ProductMoments (μ : Law R) (marginal : R → ProbabilityMeasure Probability) : Prop :=
  ∀ a : R → ℕ, moment μ a = ∏ r : R, marginalMoment (marginal r) (a r)

def FullSupport {α : Type} [TopologicalSpace α] [MeasurableSpace α]
    (ν : ProbabilityMeasure α) : Prop :=
  ∀ U : Set α, IsOpen U → U.Nonempty → (ν : Measure α) U ≠ 0

def atomCount (model : Model R I X) (r : R) : ℕ :=
  degree model r / 2 + 1

def finiteObservation (model : Model R I X) {k : ℕ}
    (nodes : Fin k → Point R) (weight : Fin k → ℝ) (x : (i : I) → X i) : ℝ :=
  ∑ j : Fin k, weight j * observation model x (nodes j)

def gridObservation (model : Model R I X)
    (nodes : (r : R) → Fin (atomCount model r) → Probability)
    (weight : (r : R) → Fin (atomCount model r) → ℝ)
    (x : (i : I) → X i) : ℝ := by
  classical
  exact ∑ j : ((r : R) → Fin (atomCount model r)),
    (∏ r : R, weight r (j r)) * observation model x (fun r => nodes r (j r))

def twoSiteLaw {A B : Type} (ν : ProbabilityMeasure Probability)
    (p : Bool → A → ℝ) (q : Bool → B → ℝ) (a : A) (b : B) : ℝ :=
  ∫ t, (p false a + (t : ℝ)*(p true a - p false a)) *
       (q false b + (t : ℝ)*(q true b - q false b)) ∂(ν : Measure Probability)

def fixedTwoSiteLaw {A B : Type} (m : ℝ)
    (p : Bool → A → ℝ) (q : Bool → B → ℝ) (a : A) (b : B) : ℝ :=
  (p false a + m*(p true a - p false a)) *
  (q false b + m*(q true b - q false b))

def tv {A : Type} [Fintype A] (p q : A → ℝ) : ℝ :=
  (∑ a : A, |p a - q a|) / 2

abbrev Rest (κ : R → Type) (r : R) :=
  (t : {t : R // t ≠ r}) → κ t.val

end

end

noncomputable section

variable {R : Type}

def fill {κ : R → Type} [DecidableEq R] (r : R) (v : κ r) (rest : Rest κ r)
    (t : R) : κ t :=
  if h : t = r then h.symm ▸ v else rest ⟨t, h⟩

end

end ReticulationMoments

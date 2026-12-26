import Mathlib

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace PatternLimits

def IsLaw {X : Type*} [Fintype X] (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

/-- The hidden chain and its conditionally independent emissions, specified by cylinder laws. -/
structure Model (S A Ω : Type*) [Fintype S] [Fintype A] [MeasurableSpace Ω] where
  law : Measure Ω
  mass_one : law Set.univ = 1
  initial : S → ℝ
  kernel : S → S → ℝ
  emission : S → A → ℝ
  initial_law : IsLaw initial
  transition_laws : ∀ s, IsLaw (kernel s)
  emission_laws : ∀ s, IsLaw (emission s)
  hidden : ℕ → Ω → S
  observed : ℕ → Ω → A
  measurable_hidden : ∀ i (s : S), MeasurableSet {ω | hidden i ω = s}
  measurable_observed : ∀ i (a : A), MeasurableSet {ω | observed i ω = a}
  cylinders : ∀ (n : ℕ) (z : Fin (n + 1) → S) (y : Fin (n + 1) → A),
    law {ω | ∀ i : Fin (n + 1), hidden i.val ω = z i ∧ observed i.val ω = y i} =
      ENNReal.ofReal (
        initial (z 0) *
        (∏ i : Fin n, kernel (z i.castSucc) (z i.succ)) *
        (∏ i : Fin (n + 1), emission (z i) (y i)))

def Reaches {S : Type*} (K : S → S → ℝ) : S → S → Prop :=
  Relation.ReflTransGen fun source target => 0 < K source target

def ClosedClass {S : Type*} (K : S → S → ℝ) (C : Set S) : Prop :=
  C.Nonempty ∧
    (∀ x ∈ C, ∀ y ∈ C, Reaches K x y) ∧
    (∀ x ∈ C, ∀ y, 0 < K x y → y ∈ C)

def ReachableClass {S : Type*} (initial : S → ℝ) (K : S → S → ℝ)
    (C : Set S) : Prop :=
  ClosedClass K C ∧ ∃ x y, 0 < initial x ∧ y ∈ C ∧ Reaches K x y

def StationaryOn {S : Type*} [Fintype S] (K : S → S → ℝ) (C : Set S)
    (π : S → ℝ) : Prop :=
  IsLaw π ∧ (∀ s ∉ C, π s = 0) ∧ ∀ y, (∑ x, π x * K x y) = π y

def classPattern {S A : Type*} [Fintype S] (emission : S → A → ℝ)
    (π : S → ℝ) (a : A) : ℝ :=
  ∑ s, π s * emission s a

def entered {S A Ω : Type*} [Fintype S] [Fintype A] [MeasurableSpace Ω]
    (m : Model S A Ω) (C : Set S) : Set Ω :=
  {ω | ∃ i, m.hidden i ω ∈ C}

noncomputable def frequency {A Ω : Type*} (observed : ℕ → Ω → A)
    (n : ℕ) (a : A) (ω : Ω) : ℝ := by
  classical
  exact (∑ i ∈ Finset.range n, if observed i ω = a then 1 else 0) / (n : ℝ)

def FrequenciesConverge {S A Ω : Type*} [Fintype S] [Fintype A]
    [MeasurableSpace Ω] (m : Model S A Ω) (p : A → ℝ) (ω : Ω) : Prop :=
  ∀ a, Tendsto (fun n => frequency m.observed n a ω) atTop (𝓝 (p a))

def FrequenciesConvergeInProbability {S A Ω : Type*} [Fintype S] [Fintype A]
    [MeasurableSpace Ω] (m : Model S A Ω) (p : A → ℝ) : Prop :=
  ∀ a ε, 0 < ε →
    Tendsto (fun n => m.law {ω | ε ≤ |frequency m.observed n a ω - p a|})
      atTop (𝓝 0)

noncomputable def refresh {S : Type*} (ρ : ℝ) (π : S → ℝ) (x y : S) : ℝ := by
  classical
  exact (1 - ρ) * (if x = y then 1 else 0) + ρ * π y

noncomputable def b (rate time : ℝ) : ℝ := (1 - Real.exp (-2 * rate * time)) / 2

noncomputable def mixedMismatch (time : ℝ) : ℝ := (b (1 / 2) time + b (3 / 2) time) / 2

/-- The estimator in Proposition 3, extended by zero outside its natural range. -/
noncomputable def distanceEstimate (mismatch : ℝ) : ℝ := by
  classical
  exact if h : ∃ t : ℝ, 0 ≤ t ∧ mixedMismatch t = mismatch then Classical.choose h else 0

end PatternLimits

module

public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal Topology

namespace AggregateSplits

abbrev CompletionFamily (E : Type*) := Finset (Finset E)

def w (x : ℝ) : ℝ := (max 0 x)^2

def offEnergy {E : Type*} [Fintype E] [DecidableEq E] (y : E → ℝ) (S : Finset E) : ℝ :=
  ∑ e ∈ Finset.univ \ S, w (y e)

def aggregate {E : Type*} [Fintype E] [DecidableEq E]
    (family : CompletionFamily E) (y : E → ℝ) : ℝ :=
  sInf {a | ∃ S ∈ family, offEnergy y S = a}

def NullSignal {E : Type*} [DecidableEq E] (family : CompletionFamily E) (μ : E → ℝ) : Prop :=
  (∀ e, 0 ≤ μ e) ∧ ∃ S ∈ family, ∀ e ∉ S, μ e = 0

def UniformCard {E : Type*} [DecidableEq E] (family : CompletionFamily E) (s : ℕ) : Prop :=
  ∀ S ∈ family, S.card = s

def DistinctCompletions {E : Type*} [DecidableEq E] (family : CompletionFamily E) : Prop :=
  ∀ S ∈ family, ∀ T ∈ family, S ⊆ T → S = T

def prob {Ω : Type*} [MeasurableSpace Ω] (law : Measure Ω) (A : Set Ω) : ℝ :=
  (law A).toReal

def stdNormal : Measure ℝ := gaussianReal 0 1

def gaussianScores (E : Type*) [Fintype E] : Measure (E → ℝ) :=
  Measure.pi (fun _ : E => stdNormal)

def chiSquare (q : ℕ) : Measure ℝ :=
  (gaussianScores (Fin q)).map (fun z => ∑ i, (z i)^2)

def positiveSquareLaw (q : ℕ) : Measure ℝ :=
  (gaussianScores (Fin q)).map (fun z => ∑ i, w (z i))

def normalCDF (t : ℝ) : ℝ := prob stdNormal (Set.Iic t)

def diagonalCount (n : ℕ) : ℕ := n * (n - 3) / 2

def excludedCount (n : ℕ) : ℕ := diagonalCount n - (n - 3)

def powerSlack {E : Type*} [Fintype E] (n : ℕ) (α : ℝ) (μ : E → ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) * (∑ e, μ e) + ((n - 3 : ℕ) : ℝ) / 2 - 22 * (n : ℝ) -
    Real.sqrt (5 * (excludedCount n : ℝ) / (4 * α))

def pairEvent {E : Type*} (crosses : E → E → Prop) (u : ℝ) (y : E → ℝ) : Prop :=
  ∃ e f, e ≠ f ∧ crosses e f ∧ u < y e ∧ u < y f

def clipped (y c : ℝ) : Set ℝ := Set.Icc (max 0 (y - c)) (max 0 (y + c))

def ContainsTree {E : Type*} [Fintype E] [DecidableEq E]
    (family : CompletionFamily E) (t c : ℝ) (y μ : E → ℝ) : Prop :=
  ∃ S ∈ family, offEnergy y S ≤ t ∧
    (∀ e ∉ S, μ e = 0) ∧ ∀ e ∈ S, μ e ∈ clipped (y e) c

inductive IntervalTriangulation : ℕ → ℕ → Finset (ℕ × ℕ) → Prop
  | side (i : ℕ) : IntervalTriangulation i (i + 1) ∅
  | split {i k j : ℕ} {L R : Finset (ℕ × ℕ)} (hik : i < k) (hkj : k < j)
      (left : IntervalTriangulation i k L) (right : IntervalTriangulation k j R) :
      IntervalTriangulation i j (insert (i,j) (L ∪ R))

def BellmanMax (weights table : ℕ → ℕ → ℝ) (n : ℕ) : Prop :=
  (∀ i, i + 1 < n → table i (i + 1) = 0) ∧
  ∀ i j, i + 1 < j → j < n →
    (∀ k, i < k → k < j → weights i j + table i k + table k j ≤ table i j) ∧
    (∃ k, i < k ∧ k < j ∧ weights i j + table i k + table k j = table i j)

end AggregateSplits

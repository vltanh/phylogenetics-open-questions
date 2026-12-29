module

public import AggregateSplits.Core

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section

namespace AggregateSplits

variable {E : Type*} [Fintype E] [DecidableEq E] {family : CompletionFamily E}

def weightsOn (a : E → ℝ) : Prop := (∀ e, 0 ≤ a e) ∧ ∑ e, a e = 1

def potential (a : E → ℝ) (t : ℝ) (x y : E → ℝ) :=
  ∑ e, a e * (Real.exp (t*(x e-y e)) + Real.exp (-t*(x e-y e)))

def average {Ω : Type*} {l : ℕ} (X : Fin l → Ω → E → ℝ) (z : Ω) (e : E) :=
  (∑ i, X i z e) / l

def siteModel {Ω : Type*} [MeasurableSpace Ω] {l : ℕ}
    (P : Measure Ω) (X : Fin l → Ω → E → ℝ) (μ : E → ℝ) : Prop :=
  (∀ i, Measurable (X i)) ∧ iIndepFun X P ∧
    (∀ i e, ∀ᵐ z ∂P, X i z e ∈ Set.Icc 0 1) ∧ ∀ i e, (∫ z, X i z e ∂P) = μ e

def discrepancy (a : E → ℝ) (x y : E → ℝ) := ∑ e, a e * |x e - y e|

def gap (I : Fin 6 → E) (x : E → ℝ) :=
  (x (I 0) + x (I 1)) - max (x (I 2) + x (I 3)) (x (I 4) + x (I 5))

def loads {Q : Type*} [Fintype Q] (I : Q → Fin 6 → E) (ω : Q → ℝ) (e : E) :=
  (∑ q, ω q * ∑ i, if I q i = e then (1:ℝ) else 0) / 6

def admissible {Q : Type*} [Fintype Q] (a : E → ℝ) (C : ℝ)
    (I : Q → Fin 6 → E) (ω : Q → ℝ) : Prop :=
  weightsOn ω ∧ ∀ e, loads I ω e ≤ C * a e

def witnessed {Q : Type*} [Fintype Q] (a : E → ℝ) (C r : ℝ)
    (I : Q → Fin 6 → E) (x : E → ℝ) : Prop :=
  ∃ ω, admissible a C I ω ∧ 6*r < ∑ q, ω q * gap (I q) x

def quartet {T : Type*} (a b c d : T) : Fin 6 → T × T :=
  ![(a,b),(c,d),(a,c),(b,d),(a,d),(b,c)]

def cutCost {T : Type*} (s : T → Bool) (x y : T) : ℝ := if s x = s y then 0 else 1

def splitDistances {T J : Type*} [Fintype J] (s : J → T → Bool) (b : J → ℝ)
    (e : T × T) := ∑ i, b i * cutCost (s i) e.1 e.2

def compatibleSupport {T J : Type*} (s : J → T → Bool) (b : J → ℝ) : Prop :=
  (∀ i, 0 ≤ b i) ∧ ∀ i, 0 < b i → ∀ j, 0 < b j →
    ∃ x y : Bool, ∀ e, s i e ≠ x ∨ s j e ≠ y

end AggregateSplits

module

public import IndependentSwitching.PersistentDefs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace IndependentSwitching

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def signedBit (u b : Bool) : ℝ := if u && b then -1 else 1

def walsh (u x : I → Bool) : ℝ := ∏ i, signedBit (u i) (x i)

def biasProduct (p : I → ℝ) (u : I → Bool) : ℝ :=
  ∏ i, if u i then 1 - 2*p i else 1

/-- The unnormalized overlap of two Boolean characters in a common state labelling. -/
def overlap (e : (I → Bool) ≃ (J → Bool)) (u : I → Bool) (v : J → Bool) : ℝ :=
  ∑ x, walsh u x * walsh v (e x)

def spectralMatch (p : I → ℝ) (q : J → ℝ) (e : (I → Bool) ≃ (J → Bool)) : Prop :=
  ∀ u v, overlap e u v ≠ 0 → biasProduct p u = biasProduct q v

def switchCost (p : ℝ) : ℝ := -Real.log |1 - 2*p|

def switchParity (p : I → ℝ) (u : I → Bool) : ℕ :=
  (∑ i, if u i = true ∧ 1/2 < p i then 1 else 0) % 2

def costSum (p : I → ℝ) (u : I → Bool) : ℝ :=
  ∑ i, if u i then switchCost (p i) else 0

/-- A parity equation and a homogeneous real linear equation per nonzero overlap. -/
def rateEquations (p : I → ℝ) (q : J → ℝ) (e : (I → Bool) ≃ (J → Bool)) : Prop :=
  ∀ u v, overlap e u v ≠ 0 →
    switchParity p u = switchParity q v ∧ costSum p u = costSum q v

def costRate (negative : Bool) (t : ℝ) : ℝ :=
  (1 - (if negative then -1 else 1) * Real.exp (-t))/2

variable {r : ℕ}

def freshSet (p : Switches r) : Set (Fin r) := {i | p.val i = 1/2}

def retainedRate (p : Switches r) (i : Persistent p) : ℝ := p.val i

/-- Resample exactly U and freeze all other coordinates. -/
def frozen (U : Set (Fin r)) : Switches r :=
  ⟨fun i => if i ∈ U then 1/2 else 0, by intro i; by_cases h : i ∈ U <;> norm_num [h]⟩

variable {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    {S : Set X} {a : A} {K : Type*}

/-- Leave b fixed outside U and average over independent resampling inside U. -/
def maskedRow (C : Channel S a) (μ : Mutation A) (U : Set (Fin C.r))
    (b : Fin C.r → Bool) (s : X → A) : ℝ :=
  uniformMean (fun y : Fin C.r → Bool =>
    (C.emission μ (fun i => if i ∈ U then y i else b i)).mass s)

def matchRows (C B : Channel S a) (μ ν : Mutation A) (p : Switches C.r) (q : Switches B.r)
    (e : (Persistent p → Bool) ≃ (Persistent q → Bool)) : Prop :=
  ∀ b, conditioned C μ p b = conditioned B ν q (e b)

abbrev Kept (U : Set (Fin r)) := {i : Fin r // i ∉ U}

/-- Conditional emissions indexed by the complement of a specified fresh set. -/
def fixedRows (C : Channel S a) (μ : Mutation A) (U : Set (Fin C.r))
    (x : Kept U → Bool) (s : X → A) : ℝ :=
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∉ U) (fun _ => Bool)
  uniformMean (fun y => (C.emission μ (e.symm (x,y))).mass s)

def labelledMatch (C B : Channel S a) (μ ν : Mutation A) (U : Set (Fin C.r)) (V : Set (Fin B.r))
    (e : (Kept U → Bool) ≃ (Kept V → Bool)) : Prop :=
  ∀ b, fixedRows C μ U b = fixedRows B ν V (e b)

/-- The decisions and costs describe all rates outside U. -/
def rateData (U : Set (Fin r)) (b : Kept U → Bool) (t : Kept U → ℝ) (p : Switches r) : Prop :=
  freshSet p = U ∧ ∀ i : Kept U, decide (1/2 < p.val i) = b i ∧ switchCost (p.val i) = t i

def homogeneousSystem (b : I → Bool) (t : I → ℝ) (c : J → Bool) (s : J → ℝ)
    (e : (I → Bool) ≃ (J → Bool)) : Prop :=
  ∀ u v, overlap e u v ≠ 0 →
    ((∑ i, if u i = true ∧ b i = true then 1 else 0 : ℕ) % 2 =
      (∑ j, if v j = true ∧ c j = true then 1 else 0 : ℕ) % 2) ∧
    (∑ i, if u i then t i else 0) = (∑ j, if v j then s j else 0)

end IndependentSwitching

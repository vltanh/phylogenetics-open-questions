import Mathlib

/-!
Finite, discrete experiment definitions for the independent-switching draft.
This file has no theorem declarations. The model uses actual finite outcome laws,
not a predicate asserting identifiability. The only abstract routing interface is
a deterministic map from an initial state and switch mask to the state at a site.
-/

open scoped BigOperators

noncomputable section

namespace IndependentSwitching

universe u v w z

structure FiniteLaw (A : Type u) [Fintype A] where
  mass : A → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1

def mean {A : Type u} [Fintype A] (P : FiniteLaw A) (f : A → ℝ) : ℝ :=
  ∑ a, P.mass a * f a

def emissionWeight {T : Type u} {I : Type v} {A : Type w}
    [Fintype I] [Fintype A] (P : T → FiniteLaw A)
    (state : I → T) (x : I → A) : ℝ :=
  ∏ i, (P (state i)).mass (x i)

def productScore {I : Type u} {A : Type v} [Fintype I]
    (g : I → A → ℝ) (x : I → A) : ℝ :=
  ∏ i, g i (x i)

def conditionalScore {T : Type u} {I : Type v} {A : Type w}
    [Fintype I] [Fintype A] (P : T → FiniteLaw A)
    (g : I → A → ℝ) (state : I → T) : ℝ :=
  ∏ i, mean (P (state i)) (g i)

def blockMass {O : Type u} {T : Type v} {I : Type w} {A : Type z}
    [Fintype O] [Fintype I] [Fintype A]
    (W : FiniteLaw O) (P : T → FiniteLaw A) (state : O → I → T)
    (x : I → A) : ℝ :=
  ∑ o, W.mass o * emissionWeight P (state o) x

def observedScore {O : Type u} {T : Type v} {I : Type w} {A : Type z}
    [Fintype O] [Fintype I] [DecidableEq I] [Fintype A]
    (W : FiniteLaw O) (P : T → FiniteLaw A) (state : O → I → T)
    (g : I → A → ℝ) : ℝ :=
  ∑ x : I → A, blockMass W P state x * productScore g x

def initialMass {O : Type u} {T : Type v} [Fintype O] [DecidableEq T]
    (W : FiniteLaw O) (initial : O → T) (t : T) : ℝ :=
  ∑ o, if initial o = t then W.mass o else 0

def changeMass {O : Type u} {T : Type v} {I : Type w}
    [Fintype O] [Fintype I] [DecidableEq T]
    (W : FiniteLaw O) (initial : O → T) (state : O → I → T) : ℝ :=
  ∑ o, if (∀ i, state o i = initial o) then 0 else W.mass o

def indicator {T : Type u} [DecidableEq T] (s t : T) : ℝ :=
  if s = t then 1 else 0

def centeredFactor {T : Type u} {I : Type v} {A : Type w} [Fintype A]
    (P : T → FiniteLaw A) (t : T) (rival : I → T)
    (probe : I → A → ℝ) (i : I) (a : A) : ℝ :=
  (probe i a - mean (P (rival i)) (probe i)) /
    (mean (P t) (probe i) - mean (P (rival i)) (probe i))

def scoreBound {T : Type u} {I : Type v} {A : Type w}
    [Fintype I] [Fintype A]
    (P : T → FiniteLaw A) (t : T) (rival : I → T)
    (probe : I → A → ℝ) : ℝ :=
  ∏ i, 1 / |mean (P t) (probe i) - mean (P (rival i)) (probe i)|

def bernoulliMass (p : ℝ) (b : Bool) : ℝ :=
  if b then p else 1 - p

def switchMass {J : Type u} [Fintype J] (p : J → ℝ) (mask : J → Bool) : ℝ :=
  ∏ j, bernoulliMass (p j) (mask j)

def noSwitchMass {J : Type u} [Fintype J] (p : J → ℝ) : ℝ :=
  ∏ j, (1 - p j)

def switchBudget {J : Type u} [Fintype J] (p : J → ℝ) : ℝ :=
  ∑ j, p j

/- A switch indexed by j occurs between sites j and j+1. Site i therefore uses
   exactly the switches j<i. Parity is cumulative XOR, written arithmetically to
   avoid an order-dependent fold. -/
def xorState {r L : ℕ}
    (o : (Fin r → Bool) × ((Fin (L - 1) × Fin r) → Bool))
    (i : Fin L) (v : Fin r) : Bool :=
  Bool.xor (o.1 v) (decide
    ((∑ j : Fin (L - 1),
      if j.val < i.val then (if o.2 (j, v) then (1 : ℕ) else 0) else 0) % 2 = 1))

def vertexSwitchProbability {r L : ℕ} (p : Fin r → ℝ)
    (jv : Fin (L - 1) × Fin r) : ℝ := p jv.2

end IndependentSwitching

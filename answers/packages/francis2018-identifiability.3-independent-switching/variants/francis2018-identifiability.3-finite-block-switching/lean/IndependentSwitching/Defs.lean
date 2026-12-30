module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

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

end

open scoped BigOperators
noncomputable section

namespace IndependentSwitching

universe u v

def bitTransition (p : ℝ) (a b : Bool) : ℝ := if a = b then 1 - p else p

def cubeTransition {I : Type u} [Fintype I] (p : I → ℝ)
    (x y : I → Bool) : ℝ := ∏ i, bitTransition (p i) (x i) (y i)

def matrixSquare {S : Type u} [Fintype S] (K : S → S → ℝ) (x y : S) : ℝ :=
  ∑ z, K x z * K z y

def squaredRate (p : ℝ) : ℝ := 2 * p * (1 - p)

def cubeBetween {I : Type u} (x y z : I → Bool) : Prop :=
  ∀ i, x i = y i → z i = x i

def cubeFlip {I : Type u} [DecidableEq I] (x : I → Bool) (i : I) : I → Bool :=
  fun j => if j = i then !(x j) else x j

def matrixEdge {S : Type u} (K : S → S → ℝ) (x y : S) : Prop :=
  x ≠ y ∧ ∀ z, K x z * K z y = K x x * K x y → z = x ∨ z = y

def edgeRate {S : Type u} (K : S → S → ℝ) (x y : S) : ℝ :=
  K x y / (K x x + K x y)

def boundaryFrozenRates : Bool → ℝ := fun b => if b then 0 else 1
def boundaryFlippingRates : Bool → ℝ := fun _ => 1

def shearBits (x : Bool → Bool) : Bool → Bool :=
  fun b => if b then Bool.xor (x false) (x true) else x false

end IndependentSwitching

end

open scoped BigOperators
noncomputable section

namespace IndependentSwitching

universe u v w

def halfKernel {I : Type u} {J : Type v} [Fintype I] [Fintype J]
    (p : I → ℝ) (x y : (I → Bool) × (J → Bool)) : ℝ :=
  cubeTransition (Sum.elim p (fun _ : J => (1 / 2 : ℝ)))
    (Sum.elim x.1 x.2) (Sum.elim y.1 y.2)

def sameTransitionRow {S : Type u} (K : S → S → ℝ) (x y : S) : Prop :=
  ∀ z, K x z = K y z

end IndependentSwitching

end

namespace IndependentSwitching

section

open Finset

universe u

/-- A reduction at leaves a,b. The boolean marks b as the reticulation leaf. -/
structure Peel (X : Type u) where
  a : X
  b : X
  hybrid : Bool

inductive PairKind where
  | ordinary | hybrid | other
  deriving DecidableEq

variable {X : Type u} [DecidableEq X]

/-- The kind of a leaf pair, tracked directly through the cherry insertions. -/
def pairKind : List (Peel X) → X → X → PairKind
  | [], _, _ => .other
  | t :: w, x, y =>
      if (x = t.a ∧ y = t.b) ∨ (x = t.b ∧ y = t.a) then
        if t.hybrid then .hybrid else .ordinary
      else if x = t.b ∨ y = t.b then
        if t.hybrid ∧ pairKind w x y = .ordinary then .hybrid else .other
      else if x = t.a ∨ y = t.a then .other
      else pairKind w x y

/-- The generating function of resolved lengths, evaluated at z.
Only distinct, active leaf pairs enter the observations. -/
noncomputable def pairSignal (z : ℝ) : List (Peel X) → X → X → ℝ
  | [], _, _ => z ^ 4
  | t :: w, x, y =>
      if (x = t.a ∧ y = t.b) ∨ (x = t.b ∧ y = t.a) then
        if t.hybrid then (z ^ 3 + z ^ 2 * pairSignal z w x y) / 2 else z ^ 2
      else if x = t.b then
        if t.hybrid then (z ^ 2 * pairSignal z w t.a y + z * pairSignal z w x y) / 2
        else z * pairSignal z w t.a y
      else if y = t.b then
        if t.hybrid then (z ^ 2 * pairSignal z w x t.a + z * pairSignal z w x y) / 2
        else z * pairSignal z w x t.a
      else if x = t.a ∨ y = t.a then z * pairSignal z w x y
      else pairSignal z w x y

def peelablePairs (S : Set X) (w : List (Peel X)) : Set (X × X) :=
  {xy | xy.1 ∈ S ∧ xy.2 ∈ S ∧ xy.1 ≠ xy.2 ∧ pairKind w xy.1 xy.2 ≠ .other}

/-- A fixed choice of a reducible pair determines the reduction order.
A hybrid step can reverse the chosen pair in order to put the hybrid last. -/
def orderedHistory (pick : Set (X × X) → X × X) : Set X → List (Peel X) → Prop
  | _, [] => True
  | S, t :: w =>
      t.a ∈ S ∧ t.b ∈ S ∧ t.a ≠ t.b ∧
      (t.hybrid = true → ∃ c ∈ S, c ≠ t.a ∧ c ≠ t.b) ∧
      (pick (peelablePairs S (t :: w)) = (t.a, t.b) ∨
        (t.hybrid = true ∧ pick (peelablePairs S (t :: w)) = (t.b, t.a))) ∧
      orderedHistory pick (if t.hybrid then S else S \ {t.b}) w

def sameSignals (S : Set X) (z : ℝ) (w v : List (Peel X)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → pairSignal z w x y = pairSignal z v x y

end

end IndependentSwitching

namespace IndependentSwitching

section

open Finset

universe u v

variable {X : Type u} [DecidableEq X] {A : Type v} [Fintype A] [DecidableEq A]

/-- Leaf distances in one resolution of a cherry insertion.
The flag selects the parent away from a at a hybrid insertion. -/
def insertDistances (t : Peel X) (far : Bool) (d : X → X → ℕ) (x y : X) : ℕ :=
  if (x = t.a ∧ y = t.b) ∨ (x = t.b ∧ y = t.a) then
    if t.hybrid then (if far then d x y + 2 else 3) else 2
  else if x = t.b then
    if t.hybrid then (if far then d x y + 1 else d t.a y + 2) else d t.a y + 1
  else if y = t.b then
    if t.hybrid then (if far then d x y + 1 else d x t.a + 2) else d x t.a + 1
  else if x = t.a ∨ y = t.a then d x y + 1
  else d x y

/-- Uniform initial parent choices. Terminal histories have no active pair. -/
noncomputable def resolutionMean : List (Peel X) → ((X → X → ℕ) → ℝ) → ℝ
  | [], f => f (fun _ _ => 4)
  | t :: w, f =>
    let g := f ∘ insertDistances t false
    if t.hybrid then (resolutionMean w g + resolutionMean w (f ∘ insertDistances t true)) / 2
    else resolutionMean w g

/-- Mutations on a path with one transition probability per alternative letter. -/
noncomputable def pathChannel (μ : ℝ) (a b : A) : ℕ → ℝ
  | 0 => indicator a b
  | d + 1 =>
    ∑ c, pathChannel μ a c d *
      (if c = b then 1 - ((Fintype.card A : ℝ) - 1) * μ else μ)

noncomputable def pairLaw (μ : ℝ) (w : List (Peel X)) (x y : X) (a b : A) : ℝ :=
  resolutionMean w (fun d => pathChannel μ a b (d x y) / Fintype.card A)

end

end IndependentSwitching

namespace IndependentSwitching

section

open Finset

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I] {A : Type v} [Fintype A]

noncomputable def twoSiteMass (p : I → ℝ) (P : (I → Bool) → FiniteLaw A) (a b : A) : ℝ :=
  (∑ x, ∑ y, cubeTransition p x y * (P x).mass a * (P y).mass b) / 2 ^ Fintype.card I

noncomputable def cubeScore (p : I → ℝ) (g : (I → Bool) → ℝ) : ℝ :=
  ∑ x, ∑ y, cubeTransition p x y * g x * g y

end

end IndependentSwitching

module

public import IndependentSwitching.ProfileDefs
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.NormNum

@[expose] public section

open scoped BigOperators

noncomputable section

namespace IndependentSwitching

section

universe u

structure FiniteLaw (A : Type u) [Fintype A] where
  mass : A → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1

def mean {A : Type u} [Fintype A] (P : FiniteLaw A) (f : A → ℝ) : ℝ :=
  ∑ a, P.mass a * f a

def indicator {T : Type u} [DecidableEq T] (s t : T) : ℝ :=
  if s = t then 1 else 0

def bitTransition (p : ℝ) (a b : Bool) : ℝ := if a = b then 1 - p else p

def cubeTransition {I : Type u} [Fintype I] (p : I → ℝ)
    (x y : I → Bool) : ℝ := ∏ i, bitTransition (p i) (x i) (y i)

def cubeFlip {I : Type u} [DecidableEq I] (x : I → Bool) (i : I) : I → Bool :=
  fun j => if j = i then !(x j) else x j

end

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

section

open Finset

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I] {A : Type v} [Fintype A]

noncomputable def twoSiteMass (p : I → ℝ) (P : (I → Bool) → FiniteLaw A) (a b : A) : ℝ :=
  (∑ x, ∑ y, cubeTransition p x y * (P x).mass a * (P y).mass b) / 2 ^ Fintype.card I

noncomputable def cubeScore (p : I → ℝ) (g : (I → Bool) → ℝ) : ℝ :=
  ∑ x, ∑ y, cubeTransition p x y * g x * g y

end


section

variable {X : Type*} [DecidableEq X]

def hybridCount : List (Peel X) → ℕ
  | [] => 0
  | ⟨_, _, false⟩ :: w => hybridCount w
  | ⟨_, _, true⟩ :: w => hybridCount w + 1

def resolutionDistance : (w : List (Peel X)) → Bits (hybridCount w) → X → X → ℕ
  | [], _ => fun _ _ => 4
  | ⟨x, y, false⟩ :: w, s => insertDistances ⟨x, y, false⟩ false (resolutionDistance w s)
  | ⟨x, y, true⟩ :: w, s => insertDistances ⟨x, y, true⟩ s.1 (resolutionDistance w s.2)

abbrev ActivePair (S : Set X) := {i : X × X // i.1 ∈ S ∧ i.2 ∈ S ∧ i.1 ≠ i.2}

def lengthProfile (S : Set X) (w : List (Peel X)) :
    ActivePair S → Bits (hybridCount w) → ℕ :=
  fun i s => resolutionDistance w s i.val.1 i.val.2

def anchored (S : Set X) (w : List (Peel X)) : Prop :=
  ∃ (i : ActivePair S) (a : ℕ), ∀ s, lengthProfile S w i s = a

def pairSeparated (S : Set X) (w : List (Peel X)) : Prop :=
  ∀ s t : Bits (hybridCount w), s ≠ t →
    ∃ i : ActivePair S, lengthProfile S w i s ≠ lengthProfile S w i t

variable [Fintype X] {A H : Type*} [Fintype A] [DecidableEq A] [Fintype H]

def letterPair (a : A) (x y : X) (row : (X → A) → ℝ) : ℝ :=
  ∑ r, row r * (indicator (r x) a * indicator (r y) a)

def contrast (a : A) (x y : X) (row : (X → A) → ℝ) : ℝ :=
  ((Fintype.card A : ℝ)^2 * letterPair a x y row - 1) / ((Fintype.card A : ℝ) - 1)

def pathEmissions (S : Set X) (w : List (Peel X)) (a : A) (μ : ℝ)
    (M : Model H (X → A)) (e : H ≃ Bits (hybridCount w)) : Prop :=
  ∀ s (i : ActivePair S),
    letterPair a i.val.1 i.val.2 (M.emission s) =
      pathChannel μ a a (lengthProfile S w i (e s)) / Fintype.card A

end

end IndependentSwitching

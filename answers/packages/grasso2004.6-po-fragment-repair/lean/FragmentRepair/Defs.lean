import Mathlib

open scoped BigOperators

namespace FragmentRepair

/-- The immutable thread arcs and symbols, and a finite library of supported match pairs.
The results hold for lists of pairs, including ungapped fragments. -/
structure Model (V F S : Type*) where
  thread : Finset (V × V)
  symbol : V → S
  «matches» : F → Finset (V × V)
  weight : F → ℝ
  nonnegative : ∀ f, 0 ≤ weight f

variable {V F S : Type*}

def Arc (M : Model V F S) (A : Finset F) : Option F → V → V → Prop
  | none => fun u v => (u, v) ∈ M.thread
  | some f => fun u v => f ∈ A ∧ ((u, v) ∈ M.«matches» f ∨ (v, u) ∈ M.«matches» f)

/-- Each step records the provenance of the particular directed arc used. -/
inductive Walk (M : Model V F S) (A : Finset F) : V → V → List (Option F) → Prop
  | refl (u) : Walk M A u u []
  | step {u v w l rest} :
      Arc M A l u v → Walk M A v w rest → Walk M A u w (l :: rest)

def Consistent (M : Model V F S) (A : Finset F) : Prop :=
  ∃ rank : V → ℕ,
    (∀ e ∈ M.thread, rank e.1 < rank e.2) ∧
    ∀ f ∈ A, ∀ e ∈ M.«matches» f, rank e.1 = rank e.2

def EqualColumn (M : Model V F S) (A : Finset F) (u v : V) : Prop :=
  ∃ labels, Walk M A u v labels ∧ none ∉ labels

def StrictReach (M : Model V F S) (A : Finset F) (u v : V) : Prop :=
  ∃ labels, Walk M A u v labels ∧ none ∈ labels

def letterNode (M : Model V F S) (rank : V → ℕ) (v : V) : ℕ × S :=
  (rank v, M.symbol v)

variable [DecidableEq F]

def ValidRelease
    (M : Model V F S) (A H P D : Finset F) (k : ℕ) : Prop :=
  D ⊆ A \ H ∧ D.card ≤ k ∧ Consistent M ((A \ D) ∪ P)

noncomputable def weight (M : Model V F S) (A : Finset F) : ℝ :=
  ∑ f ∈ A, M.weight f

def ProposedImprovement
    (M : Model V F S) (A H P D : Finset F) (packetCap releaseCap : ℕ) : Prop :=
  Disjoint A P ∧ 1 ≤ P.card ∧ P.card ≤ packetCap ∧
  ValidRelease M A H P D releaseCap ∧ weight M D < weight M P

def crosses (X : Finset V) (e : V × V) : Prop :=
  (e.1 ∈ X ∧ e.2 ∉ X) ∨ (e.2 ∈ X ∧ e.1 ∉ X)

noncomputable def cutReleases (M : Model V F S) (A H : Finset F) (X : Finset V) :
    Finset F := by
  classical
  exact (A \ H).filter (fun f => ∃ e ∈ M.«matches» f, crosses X e)

def safeSide (M : Model V F S) (H : Finset F) (s t : V) (X : Finset V) : Prop :=
  s ∈ X ∧ t ∉ X ∧ (∀ e ∈ M.thread, e.1 ∈ X → e.2 ∈ X) ∧
    ∀ f ∈ H, ∀ e ∈ M.«matches» f, ¬ crosses X e

end FragmentRepair

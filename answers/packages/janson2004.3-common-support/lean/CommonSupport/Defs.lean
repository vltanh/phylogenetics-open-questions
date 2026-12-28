module

public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Push

/-! Finite boundary laws and a finite algorithm for their support equality. -/
@[expose] public section

namespace CommonSupport

open scoped BigOperators

variable (A B : Type)

/-- A labelling of the leaves of the complete `B`-branching tree of height `n`. -/
def Boundary : ℕ → Type _
  | 0 => A
  | n + 1 => B → Boundary n

variable {A B}

/-- Positive-weight extendibility of a boundary from a prescribed root state. -/
def Supports (R : A → A → Prop) : (n : ℕ) → A → Boundary A B n → Prop
  | 0, a, t => a = t
  | n + 1, a, t => ∀ b : B, ∃ c : A, R a c ∧ Supports R n c (t b)

variable [Fintype A] [DecidableEq A] [Fintype B]

/-- The actual finite-state broadcast probability, including all hidden states. -/
noncomputable def boundaryProbability (M : A → A → NNReal) :
    (n : ℕ) → A → Boundary A B n → NNReal
  | 0, a, t => by
      classical
      exact if a = t then 1 else 0
  | n + 1, a, t => ∏ b : B, ∑ c : A, M a c * boundaryProbability M n c (t b)

/-- Equality of the supports of all root-conditioned boundary distributions. -/
def CommonAt (R : A → A → Prop) (n : ℕ) : Prop :=
  ∀ (a a' : A) (t : Boundary A B n), Supports R n a t ↔ Supports R n a' t

/-- A boundary possible at `p.1`, but impossible at every state in `p.2`. -/
def Witness (R : A → A → Prop) (n : ℕ) (p : A × Finset A) : Prop :=
  ∃ t : Boundary A B n, Supports R n p.1 t ∧ ∀ a ∈ p.2, ¬ Supports R n a t

/-- All possible exclusion positions at height zero. -/
def initial : Finset (A × Finset A) := Finset.univ.filter fun p => p.1 ∉ p.2

/-- The local obstruction rule. Each excluded parent is blocked at some child. -/
def CanStep (R : A → A → Prop) (E : Finset (A × Finset A))
    (p : A × Finset A) : Prop :=
  ∃ (child : B → A) (block : B → Finset A),
    (∀ b, R p.1 (child b) ∧ (child b, block b) ∈ E) ∧
      ∀ a ∈ p.2, ∃ b, ∀ c, R a c → c ∈ block b

/-- A finite graph operation; only the zero pattern of a channel is used. -/
noncomputable def step (R : A → A → Prop) (E : Finset (A × Finset A)) :
    Finset (A × Finset A) := by
  classical
  exact Finset.univ.filter (CanStep (B := B) R E)

noncomputable def exclusions (R : A → A → Prop) : ℕ → Finset (A × Finset A)
  | 0 => initial
  | n + 1 => step (B := B) R (exclusions R n)

/-- The explicit height bound; at least one position is deleted per nonstationary round. -/
def heightBound : ℕ := (initial (A := A)).card

/-- A finite obstruction to ever having equal supports. -/
def BlockingFamily (R : A → A → Prop) (E : Finset (A × Finset A)) : Prop :=
  E ⊆ initial ∧ E ⊆ step (B := B) R E ∧ ∃ a a' : A, (a, {a'}) ∈ E

end CommonSupport

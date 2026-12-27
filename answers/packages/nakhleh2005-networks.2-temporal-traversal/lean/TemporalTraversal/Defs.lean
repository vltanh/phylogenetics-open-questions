module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.List.Count
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Logic.Relation
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Push

set_option autoImplicit false

@[expose] public section

namespace TemporalTraversal

abbrev Cluster (X : Type) := Finset X
abbrev Family (X : Type) := Finset (Cluster X)

inductive Event
  | tree
  | reticulation
  deriving DecidableEq, BEq

variable {X : Type} [DecidableEq X]

def Private (A : Family X) : Prop :=
  ∀ C ∈ A, ∃ x ∈ C, ∀ D ∈ A, x ∈ D → D = C

def Step : Event → Family X → Family X → Prop
  | .tree, A, B =>
      ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧
        B = insert (p ∪ q) ((A.erase p).erase q)
  | .reticulation, A, B =>
      ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
        B = insert (q ∪ r) (insert (p ∪ q) (((A.erase p).erase q).erase r))

inductive Completed : Family X → List Event → List (Family X) → Prop
  | done (labels : Cluster X) : Completed {labels} [] [{labels}]
  | cons {A B : Family X} {e : Event} {es : List Event} {tail : List (Family X)}
      (head : Step e A B) (rest : Completed B es (B :: tail)) :
      Completed A (e :: es) (A :: B :: tail)

def InTier (A : Family X) (k : ℕ) (chain : List (Family X)) : Prop :=
  ∃ events, Completed A events chain ∧ events.count .reticulation = k

def FirstChoice (A : Family X) (k : ℕ) (B : Family X) : Prop :=
  ∃ chain, InTier A k chain ∧ chain[1]? = some B

def FirstLink (A : Family X) (k : ℕ) (B C : Family X) : Prop :=
  B ≠ C ∧ ∃ D : Family X, ∃ e f g h : Event,
    Step e A B ∧ Step f B D ∧ Step g A C ∧ Step h C D ∧
    [e, f].count .reticulation = [g, h].count .reticulation ∧
    ∃ suffixEvents suffixStates, Completed D suffixEvents suffixStates ∧
      ([e, f] ++ suffixEvents).count .reticulation = k

def OneRank (c d : List (Family X)) : Prop :=
  ∃ l r : List (Family X), ∃ u v : Family X,
    l ≠ [] ∧ r ≠ [] ∧ u ≠ v ∧ c = l ++ (u :: r) ∧ d = l ++ (v :: r)

def TierMove (A : Family X) (k : ℕ) (c d : List (Family X)) : Prop :=
  InTier A k c ∧ InTier A k d ∧ OneRank c d

def ProfileMove (A : Family X) (profile : List Event) (c d : List (Family X)) : Prop :=
  Completed A profile c ∧ Completed A profile d ∧ OneRank c d

def singletonFamily [Fintype X] : Family X :=
  Finset.univ.image (fun x : X => ({x} : Cluster X))

end TemporalTraversal

module

public import Mathlib

@[expose] public section

namespace TripletBudget

open scoped BigOperators

universe u v

/-- A rooted phylogenetic tree as its hierarchy of descendant leaf sets. -/
structure Tree (α : Type u) [Fintype α] [DecidableEq α] where
  clades : Finset (Finset α)
  univ_mem : Finset.univ ∈ clades
  singleton_mem : ∀ a : α, {a} ∈ clades
  nonempty : ∀ C ∈ clades, C.Nonempty
  nested : ∀ A ∈ clades, ∀ B ∈ clades, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

/-- The maximal proper subclades, which are the immediate children of C. -/
noncomputable def children {α : Type u} [Fintype α] [DecidableEq α]
    (T : Tree α) (C : Finset α) : Finset (Finset α) := by
  classical
  exact T.clades.filter fun D =>
    D ⊂ C ∧ ¬ ∃ E ∈ T.clades, D ⊂ E ∧ E ⊂ C

def internals {α : Type u} [Fintype α] [DecidableEq α]
    (T : Tree α) : Finset (Finset α) :=
  T.clades.filter fun C => 2 ≤ C.card

def binary {α : Type u} [Fintype α] [DecidableEq α] (T : Tree α) : Prop :=
  ∀ C ∈ internals T, (children T C).card = 2

noncomputable def rootSplit {α : Type u} [Fintype α] [DecidableEq α]
    (T : Tree α) : Finset (Finset α) :=
  children T Finset.univ

/-- A resolved answer on three distinct labels. -/
structure Outcome (α : Type u) [DecidableEq α] where
  pair : Finset α
  outgroup : α
  pair_card : pair.card = 2
  outside : outgroup ∉ pair

def Outcome.labels {α : Type u} [DecidableEq α] (o : Outcome α) : Finset α :=
  insert o.outgroup o.pair

def displays {α : Type u} [Fintype α] [DecidableEq α]
    (T : Tree α) (o : Outcome α) : Prop :=
  ∃ C ∈ T.clades, o.pair ⊆ C ∧ o.outgroup ∉ C

def candidates {α : Type u} [Fintype α] [DecidableEq α]
    (R : Set (Outcome α)) : Set (Tree α) :=
  {T | binary T ∧ ∀ o ∈ R, displays T o}

noncomputable def ahoComponents {α : Type u} [Fintype α] [DecidableEq α]
    (R : Set (Outcome α)) (S : Finset α) : Finset (Finset α) := by
  classical
  let edge : α → α → Prop := fun a b =>
    ∃ o ∈ R, o.labels ⊆ S ∧ a ≠ b ∧ a ∈ o.pair ∧ b ∈ o.pair
  exact S.image fun a => S.filter (Relation.EqvGen edge a)

noncomputable def rootFirstBound {α : Type u} [Fintype α] [DecidableEq α]
    (R : Set (Outcome α)) (T : Tree α) : ℕ :=
  ∑ C ∈ internals T, (ahoComponents R C).card - 2

/-- The constant answer case includes unreachable states, whose candidate set is empty. -/
def fixedOutput {α : Type u} [Fintype α] [DecidableEq α] {β : Type v}
    (output : Tree α → β) (C : Set (Tree α)) : Prop :=
  C = ∅ ∨ ∃ value : β, ∀ T ∈ C, output T = value

/-- A branch retains exactly the trees displaying the queried answer. -/
def branch {α : Type u} [Fintype α] [DecidableEq α]
    (C : Set (Tree α)) (o : Outcome α) : Set (Tree α) :=
  {T ∈ C | displays T o}

/-- Finite strategy with a pathwise bound for every candidate and a common depth limit. -/
def solvableWithin {α : Type u} [Fintype α] [DecidableEq α] {β : Type v}
    (output : Tree α → β) (C : Set (Tree α)) (budget : Tree α → ℕ) :
    ℕ → Prop
  | 0 => fixedOutput output C
  | depth + 1 =>
      fixedOutput output C ∨
        (∃ q : Finset α, q.card = 3 ∧
          (∀ T ∈ C, 0 < budget T) ∧
          ∀ o : Outcome α, o.labels = q →
            solvableWithin output (branch C o) (fun T => budget T - 1) depth)

def solvable {α : Type u} [Fintype α] [DecidableEq α] {β : Type v}
    (output : Tree α → β) (C : Set (Tree α)) (depth : ℕ) : Prop :=
  solvableWithin output C (fun _ => depth) depth

noncomputable def optimalDepth {α : Type u} [Fintype α] [DecidableEq α]
    (R : Set (Outcome α)) : ℕ :=
  sInf {d | solvable id (candidates R) d}

def forcedBackbone {α : Type u} [Fintype α] [DecidableEq α]
    (R : Set (Outcome α)) (B : Tree α) : Prop :=
  ∀ C, C ∈ B.clades ↔ ∀ T ∈ candidates R, C ∈ T.clades

def allRefine {α : Type u} [Fintype α] [DecidableEq α]
    (R : Set (Outcome α)) (B : Tree α) : Prop :=
  ∀ T ∈ candidates R, B.clades ⊆ T.clades

/-- Projection to the labels given by the child clades of one vertex. -/
noncomputable def localOutcomes {α : Type u} [Fintype α] [DecidableEq α]
    (R : Set (Outcome α)) (B : Tree α) (V : Finset α) :
    Set (Outcome ↥(children B V)) := by
  classical
  exact {p | ∃ o ∈ R, ∃ a b : α, ∃ A D : ↥(children B V),
    o.pair = {a, b} ∧ a ∈ A.val ∧ b ∈ D.val ∧
      o.outgroup ∈ p.outgroup.val ∧ p.pair = {A, D}}

noncomputable def localBudgetSum {α : Type u} [Fintype α] [DecidableEq α]
    (R : Set (Outcome α)) (B : Tree α) : ℕ := by
  classical
  exact ∑ V ∈ internals B, optimalDepth (localOutcomes R B V)

/-- The hierarchy of the resolution induced on the child clades of V. -/
noncomputable def projectClades {α : Type u} [Fintype α] [DecidableEq α]
    (T B : Tree α) (V : Finset α) : Set (Finset ↥(children B V)) := by
  classical
  exact {S | S.Nonempty ∧ ∃ C ∈ T.clades, C ⊆ V ∧
    S = Finset.univ.filter (fun D : ↥(children B V) => D.val ⊆ C)}

end TripletBudget

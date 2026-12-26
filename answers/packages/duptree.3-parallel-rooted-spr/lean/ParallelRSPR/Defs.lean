import Mathlib

set_option autoImplicit false

open scoped BigOperators

namespace ParallelRSPR

noncomputable section

def proper {X : Type*} (a b : Finset X) : Prop :=
  a ⊆ b ∧ a ≠ b

def binaryClades {X : Type*} [Fintype X] [DecidableEq X]
    (clades : Finset (Finset X)) : Prop :=
  Finset.univ ∈ clades ∧ (∀ x : X, {x} ∈ clades) ∧
  (∀ c ∈ clades, c.Nonempty) ∧
  (∀ a ∈ clades, ∀ b ∈ clades, a ⊆ b ∨ b ⊆ a ∨ Disjoint a b) ∧
  ∀ c ∈ clades, 1 < c.card →
    ∃ a ∈ clades, ∃ b ∈ clades, Disjoint a b ∧ a ∪ b = c

def meet {X : Type*} [Fintype X] [DecidableEq X]
    (clades : Finset (Finset X)) (taxa : Finset X) : Finset X := by
  classical
  exact Finset.univ.filter fun x => ∀ c ∈ clades, taxa ⊆ c → x ∈ c

def insideClades {X : Type*} [DecidableEq X] (clades : Finset (Finset X))
    (prune : Finset X) : Finset (Finset X) := by
  classical
  exact clades.filter fun c => c ⊆ prune

def backbone {X : Type*} [DecidableEq X] (clades : Finset (Finset X))
    (prune : Finset X) : Finset (Finset X) := by
  classical
  exact (clades.image fun c => c \ prune).filter Finset.Nonempty

def regraft {X : Type*} [DecidableEq X] (clades : Finset (Finset X))
    (prune target : Finset X) : Finset (Finset X) := by
  classical
  exact insert (prune ∪ target) (insideClades clades prune ∪
    (backbone clades prune).image (fun c => if proper target c then c ∪ prune else c))

def dup {X : Type*} [Fintype X] [DecidableEq X] (C : Finset (Finset X))
    (left right : Finset X) : Prop :=
  meet C (left ∪ right) = meet C left ∨ meet C (left ∪ right) = meet C right

def mixedOutside {X : Type*} [Fintype X] [DecidableEq X]
    (B : Finset (Finset X)) (target a b : Finset X) : Prop :=
  a ⊆ b ∨ b ⊆ a ∨
    ¬∃ side ∈ B, proper side (meet B (a ∪ b)) ∧ a ⊆ side ∧ target ⊆ side

def eventDup {X : Type*} [Fintype X] [DecidableEq X]
    (C : Finset (Finset X)) (prune target left right : Finset X) : Prop :=
  let A := insideClades C prune
  let B := backbone C prune
  let lA := left ∩ prune
  let rA := right ∩ prune
  let lB := left \ prune
  let rB := right \ prune
  if (lA ∪ rA).Nonempty then
    if (lB ∪ rB).Nonempty then
      if lA.Nonempty then
        if rA.Nonempty then True
        else if lB.Nonempty then mixedOutside B target (meet B lB) (meet B rB)
        else proper target (meet B rB)
      else if rB.Nonempty then mixedOutside B target (meet B rB) (meet B lB)
      else proper target (meet B lB)
    else dup A left right
  else dup B left right

def indicator (p : Prop) : ℤ := by
  classical
  exact if p then 1 else 0

structure Event where
  start : ℕ
  stop : ℕ
  weight : ℤ

def active (event : Event) (j : ℕ) : ℤ :=
  indicator (event.start ≤ j ∧ j < event.stop) * event.weight

def difference (event : Event) (j : ℕ) : ℤ :=
  (indicator (j = event.start) - indicator (j = event.stop)) * event.weight

def preferred {C : Type*} (score : C → ℤ) (rank : C → ℕ) (a b : C) : Prop :=
  score a < score b ∨ (score a = score b ∧ rank a ≤ rank b)

def leastIn {C : Type*} (precedes : C → C → Prop) (set : Finset C) (a : C) : Prop :=
  a ∈ set ∧ ∀ b ∈ set, precedes a b

def equalComponent {T : Type*} (G : SimpleGraph T) (score : T → ℤ)
    (seed : T) : Set T :=
  {v | ∃ path : List T, path.head? = some seed ∧ path.getLast? = some v ∧
    List.IsChain G.Adj path ∧ ∀ x ∈ path, score x = score seed}

end

end ParallelRSPR

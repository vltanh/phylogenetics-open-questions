module
public import Mathlib
public noncomputable section

namespace UniqueSupertree

abbrev Labels := Finset ℕ
abbrev Hierarchy := Finset Labels

/-- All clades of a rooted leaf-labelled tree, including the root and leaves. -/
def Tree (U : Labels) (H : Hierarchy) : Prop :=
  U.Nonempty ∧ U ∈ H ∧ (∀ x ∈ U, {x} ∈ H) ∧
  (∀ C ∈ H, C.Nonempty ∧ C ⊆ U) ∧
  ∀ A ∈ H, ∀ B ∈ H, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A

structure Quartet where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def Quartet.taxa (q : Quartet) : Labels := {q.a,q.b,q.c,q.d}

/-- Canonical order of the two pairs and of the entries in each pair. -/
def Quartet.valid (q : Quartet) (X : Labels) : Prop :=
  q.taxa ⊆ X ∧ q.taxa.card = 4 ∧ q.a < q.b ∧ q.c < q.d ∧ q.a < q.c

def Quartet.side (q : Quartet) (s : Bool) : Labels :=
  if s then {q.a, q.b} else {q.c, q.d}

def separates (C : Labels) (q : Quartet) : Prop :=
  (q.a ∈ C ∧ q.b ∈ C ∧ q.c ∉ C ∧ q.d ∉ C) ∨
  (q.c ∈ C ∧ q.d ∈ C ∧ q.a ∉ C ∧ q.b ∉ C)

def displays (H : Hierarchy) (q : Quartet) : Prop := ∃ C ∈ H, separates C q

structure Triple where
  a : ℕ
  b : ℕ
  c : ℕ

def hasTriple (H : Hierarchy) (t : Triple) : Prop :=
  ∃ C ∈ H, t.a ∈ C ∧ t.b ∈ C ∧ t.c ∉ C

def options (q : Quartet) (r : ℕ) (s : Bool) : Finset Triple := by
  classical
  exact if q.a = r then {⟨q.c,q.d,q.b⟩}
    else if q.b = r then {⟨q.c,q.d,q.a⟩}
    else if q.c = r then {⟨q.a,q.b,q.d⟩}
    else if q.d = r then {⟨q.a,q.b,q.c⟩}
    else if s then {⟨q.a,q.b,q.c⟩, ⟨q.a,q.b,q.d⟩}
    else {⟨q.c,q.d,q.a⟩, ⟨q.c,q.d,q.b⟩}

def exceptional (r : ℕ) (Q : Finset Quartet) := Q.filter fun q => r ∉ q.taxa

theorem rooted_alternatives (X : Labels) (r : ℕ) (H : Hierarchy) (q : Quartet)
    (ht : Tree (X.erase r) H) :
    displays H q ↔ ∃ b, ∀ t ∈ options q r b, hasTriple H t := by
  sorry

theorem branch_count (r : ℕ) (Q : Finset Quartet) :
    Nat.card ({q // q ∈ exceptional r Q} → Bool) = 2 ^ (exceptional r Q).card := by
  sorry

end UniqueSupertree

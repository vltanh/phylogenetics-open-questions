module
public import Mathlib

public section
namespace ArcChoices

/-- Arc entries are queried in increasing coordinate order. Shared endpoints
are allowed: the counting theorem also covers unlimited simple annotations. -/
structure Word (n : Nat) where
  letter : Fin n → Nat
  arc : Fin n → Fin n → Prop

abbrev Cell (n m : Nat) := Fin n × Fin m

def ordered {n m : Nat} (p q : Cell n m) := p.1 < q.1 ∧ p.2 < q.2

def Plain {n m : Nat} (A : Word n) (B : Word m) (l : List (Cell n m)) :=
  l.Pairwise ordered ∧ ∀ p ∈ l, A.letter p.1 = B.letter p.2

def ArcAligned {n m : Nat} (A : Word n) (B : Word m) (l : List (Cell n m)) :=
  Plain A B l ∧ ∀ p ∈ l, ∀ q ∈ l, p.1 < q.1 → (A.arc p.1 q.1 ↔ B.arc p.2 q.2)

def target (n m ka kb : Nat) := max (n - ka) (m - kb)

noncomputable def viable {n m : Nat} (A : Word n) (B : Word m) (L : Nat) : Finset (Cell n m) := by
  classical
  exact Finset.univ.filter fun p => ∃ l, Plain A B l ∧ L ≤ l.length ∧ p ∈ l

def compatible {n m : Nat} (A : Word n) (B : Word m) (p q : Cell n m) :=
  (ordered p q ∧ (A.arc p.1 q.1 ↔ B.arc p.2 q.2)) ∨
  (ordered q p ∧ (A.arc q.1 p.1 ↔ B.arc q.2 p.2))

def Independent {n m : Nat} (A : Word n) (B : Word m) (I : Finset (Cell n m)) :=
  ∀ p ∈ I, ∀ q ∈ I, p ≠ q → compatible A B p q

def Blocks {n m : Nat} (A : Word n) (B : Word m)
    (V : Finset (Cell n m)) (P : Finset (Finset (Cell n m))) : Prop :=
  P.biUnion id = V ∧
  (∀ g ∈ P, 1 ≤ g.card ∧ g.card ≤ 2 ∧
    ∀ p ∈ g, ∀ q ∈ g, p ≠ q → ¬ compatible A B p q) ∧
  ∀ g ∈ P, ∀ h ∈ P, g ≠ h → Disjoint g h

def index {n m : Nat} (p : Cell n m) := p.1.val * (m+1) + p.2.val

/-- Number of false clauses for the assignment selecting I: one positive
clause per missed block and q+1 copies of every incompatible-pair clause. -/
noncomputable def violations {n m : Nat} (A : Word n) (B : Word m)
    (P : Finset (Finset (Cell n m))) (I : Finset (Cell n m)) (q : Nat) : Nat := by
  classical
  exact (P.filter fun g => Disjoint g I).card +
    (q+1) * ((I ×ˢ I).filter fun z =>
      index z.1 < index z.2 ∧ ¬ compatible A B z.1 z.2).card

end ArcChoices

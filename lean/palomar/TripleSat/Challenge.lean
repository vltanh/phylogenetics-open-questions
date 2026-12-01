module

public import Mathlib

@[expose] public section

namespace TripleSat

abbrev Pair (n : ℕ) := Sym2 (Fin n)
abbrev Rel (n : ℕ) := Pair n → Pair n → Prop

/-- The two possible orders of the cherry give identical seed, premise and head relations. -/
structure Triple (n : ℕ) where
  x : Fin n
  y : Fin n
  z : Fin n
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z

variable {n : ℕ}

def Incl (Q B : Rel n) := ∀ p q, Q p q → B p q
def Support (Q : Rel n) (p : Pair n) := ∃ q, Q p q ∨ Q q p
def Trans (Q : Rel n) := ∀ p q r, Q p q → Q q r → Q p r

def Cross (Q : Rel n) :=
  ∀ (a b c d : Fin n) (p : Pair n), Support Q s(a,b) →
    Q s(a,c) p → Q s(b,d) p → Q s(a,b) p

/-- Section 3, the family whose intersection defines cl(Q). -/
def Covers (Q B : Rel n) :=
  Incl Q B ∧ Trans B ∧ Cross B ∧
    (∀ p, Support Q p → B p p) ∧ (∀ a : Fin n, B s(a,a) s(a,a))

def cl (Q : Rel n) : Rel n := fun p q => ∀ B, Covers Q B → B p q

def low (t : Triple n) : Pair n := s(t.x,t.y)
def outer₁ (t : Triple n) : Pair n := s(t.x,t.z)
def outer₂ (t : Triple n) : Pair n := s(t.y,t.z)

def seed (R : Set (Triple n)) : Rel n := fun p q =>
  ∃ t ∈ R, p = low t ∧ (q = outer₁ t ∨ q = outer₂ t)

def premise (Q : Rel n) (t : Triple n) :=
  Q (low t) (outer₁ t) ∧ Q (low t) (outer₂ t) ∧
  Q (outer₁ t) (outer₂ t) ∧ Q (outer₂ t) (outer₁ t)

def heads (Q : Rel n) (t : Triple n) :=
  Q (outer₁ t) (low t) ∧ Q (outer₂ t) (low t)

/-- Definition 5.9 tests only the six off-diagonal comparisons on the three pairs. -/
def enabled (Q : Rel n) (t : Triple n) :=
  premise Q t ∧ ¬ Q (outer₁ t) (low t) ∧ ¬ Q (outer₂ t) (low t)

def addHeads (Q : Rel n) (t : Triple n) : Rel n := fun p q =>
  Q p q ∨ ((p = outer₁ t ∨ p = outer₂ t) ∧ q = low t)

def stable (Q : Rel n) (F : Set (Triple n)) :=
  ∀ t ∈ F, premise Q t → heads Q t

/-- All finite prefixes of Definition 5.11. B may include the diagonals of Section 6.2. -/
inductive Run (B : Rel n) (F : Set (Triple n)) : Rel n → Prop
  | start : Run B F (cl B)
  | fire {Q : Rel n} (prefix : Run B F Q) (t : Triple n)
      (forbidden : t ∈ F) (active : enabled Q t) : Run B F (cl (addHeads Q t))

def Final (B : Rel n) (F : Set (Triple n)) (Q : Rel n) :=
  Run B F Q ∧ ∀ t ∈ F, ¬ enabled Q t

def Model (B : Rel n) (F : Set (Triple n)) (M : Rel n) :=
  Incl B M ∧ cl M = M ∧ stable M F

end TripleSat

namespace TripleSatChallenge

open TripleSat

theorem least_final {n : ℕ} {B Q : Rel n} {F : Set (Triple n)}
    (h : Final B F Q) :
    Model B F Q ∧ ∀ D, Model B F D → Incl Q D := by
  sorry

theorem order_independent {n : ℕ} (R F : Set (Triple n)) (Q T : Rel n)
    (q : Final (seed R) F Q) (t : Final (seed R) F T) : Q = T := by
  sorry

end TripleSatChallenge

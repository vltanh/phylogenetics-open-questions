module

public import Mathlib

@[expose] public section

namespace CanonicalSN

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

def enabled (Q : Rel n) (t : Triple n) :=
  premise Q t ∧ ¬ Q (outer₁ t) (low t) ∧ ¬ Q (outer₂ t) (low t)

def augmentedSeed (R A : Set (Triple n)) : Rel n := fun p q =>
  seed R p q ∨ ∃ t ∈ A, (p = outer₁ t ∨ p = outer₂ t) ∧ q = low t

def Carrier (B : Rel n) (p : Pair n) := Support B p ∨ ∃ x : Fin n, p = s(x,x)

def inside (p : Pair n) (W : Set (Fin n)) := ∀ x ∈ p, x ∈ W

/-- Leaf closure of a set under pair-to-pair implications from arbitrary B. -/
def leafClosure (B : Rel n) (p : Pair n) : Set (Fin n) :=
  {x | ∀ W, inside p W → (∀ a b, B a b → inside b W → inside a W) → x ∈ W}

/-- An LCA in the quotient preorder of Ebert, Lindeberg and Hellmuth, Definitions 3.4 and 3.5.
    A representative p is a least common upper bound of the singleton leaf representatives. -/
def IsPairLCA (B Q : Rel n) (u v : Fin n) (p : Pair n) :=
  Carrier B p ∧ Q s(u,u) p ∧ Q s(v,v) p ∧
    ∀ q, Carrier B q → Q s(u,u) q → Q s(v,v) q → Q p q

def Displays (B Q : Rel n) (t : Triple n) :=
  ∃ a b c, IsPairLCA B Q t.x t.y a ∧ IsPairLCA B Q t.x t.z b ∧ IsPairLCA B Q t.y t.z c ∧
    Q b c ∧ Q c b ∧ Q a b ∧ ¬ Q b a

/-- S is an SN-set and also respects the extra rules xy → z of activated triples A. -/
def closedLeaves (R A : Set (Triple n)) (S : Set (Fin n)) :=
  (∀ t ∈ R, ((t.x ∈ S ∧ t.z ∈ S) → t.y ∈ S) ∧ ((t.y ∈ S ∧ t.z ∈ S) → t.x ∈ S)) ∧
    ∀ t ∈ A, t.x ∈ S → t.y ∈ S → t.z ∈ S

def SN (R A : Set (Triple n)) (p : Pair n) : Set (Fin n) :=
  {x | ∀ W, inside p W → closedLeaves R A W → x ∈ W}

def allSupported (R : Set (Triple n)) (t : Triple n) :=
  Carrier (seed R) (low t) ∧ Carrier (seed R) (outer₁ t) ∧ Carrier (seed R) (outer₂ t)

def activeLeaf (R A : Set (Triple n)) (t : Triple n) :=
  allSupported R t ∧ t.y ∈ SN R A (outer₁ t) ∧ t.x ∈ SN R A (outer₂ t) ∧ t.z ∉ SN R A (low t)

end CanonicalSN

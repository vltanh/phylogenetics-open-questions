module
public import CladeTriplets.Defs
@[expose] public noncomputable section
namespace CladeTriplets
open Finset
open scoped Classical

variable {n : ℕ}

def thirdWeight (w : Fin n → ℚ) (U : Clade n) :=
  ((quantity w U)^3 - 3 * quantity w U * quantity (fun i => w i ^ 2) U +
    2 * quantity (fun i => w i ^ 3) U) / 6

def repeatMass (w : Fin n → ℚ) (I A : Clade n) :=
  thirdWeight w A + pairWeight w A * (quantity w I - quantity w A)

def jointMass (w : Fin n → ℚ) (I A B : Clade n) :=
  let k := quantity w (A ∩ B)
  repeatMass w I (A ∩ B) + k * (quantity w A - k) * (quantity w B - k)

def major (A : Clade n) (x y z : Fin n) : Prop :=
  (x ∈ A ∧ y ∈ A) ∨ (x ∈ A ∧ z ∈ A) ∨ (y ∈ A ∧ z ∈ A)

/-- The internal children of P. -/
def internal (T : Tree n) (P : Clade n) :=
  (children T P).filter (fun U => 1 < U.card)

def inner (T : Tree n) := T.nodes.filter (fun P => 1 < P.card)

def fanAt (T : Tree n) (P : Clade n) (x y z : Fin n) : Prop :=
  x ∈ P ∧ y ∈ P ∧ z ∈ P ∧ ¬ ∃ U ∈ internal T P, major U x y z

def fanCell (T S : Tree n) (w : Fin n → ℚ) (P Q : Clade n) :=
  let I := P ∩ Q
  thirdWeight w I -
    (∑ U ∈ internal T P, repeatMass w I (U ∩ I)) -
    (∑ V ∈ internal S Q, repeatMass w I (V ∩ I)) +
    ∑ U ∈ internal T P, ∑ V ∈ internal S Q, jointMass w I (U ∩ I) (V ∩ I)

def sameCell (T S : Tree n) (w : Fin n → ℚ) (P Q : Clade n) :=
  ∑ U ∈ internal T P, ∑ V ∈ internal S Q, strips T S w U V

/-- Process a pair with branching on either side or at least one joint leaf child. -/
def needed (T S : Tree n) (P Q : Clade n) : Prop :=
  1 < (internal T P).card ∨ 1 < (internal S Q).card ∨
    ∃ x : Fin n, parent T {x} = P ∧ parent S {x} = Q

def batch (T S : Tree n) (f : Clade n → Clade n → ℚ) :=
  ∑ P ∈ inner T, ∑ Q ∈ inner S, if needed T S P Q then f P Q else 0

end CladeTriplets

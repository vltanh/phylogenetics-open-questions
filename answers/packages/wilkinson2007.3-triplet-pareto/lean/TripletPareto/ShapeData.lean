module

public import TripletPareto.LiftData

set_option autoImplicit false

@[expose] public section

namespace TripletPareto
noncomputable section
open scoped Classical

variable {r : Nat}

def ceilingWithout (r : Nat) := 36 + 19 * (r-1) + 3 * (extra r).length

def needed : List Triple :=
  [(0,5,1),(0,5,2),(0,5,3),(0,5,4),(1,3,5),
   (2,4,5),(2,5,1),(2,5,3),(4,5,1),(4,5,3)]

def Pinned (H : Family (Label r)) :=
  Laminar H ∧ (∀ j : Fin r, ∀ q ∈ needed, Restricts H (sectionAt j) q) ∧
  ∀ q ∈ extra r, recorded H q

variable {X : Type}

abbrev Site (X : Type) := X × X × X

def Distinct (q : Site X) := q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2

def Matches (S T : Family X) (q : Site X) :=
  let (x,y,z) := q
  (Shows S x y z ∧ Shows T x y z) ∨
  (Shows S x z y ∧ Shows T x z y) ∨
  (Shows S y z x ∧ Shows T y z x)

def receives (S T : Family X) (q : Site X) := if Matches S T q then 1 else 0

def credit (A B H : Family X) (q : Site X) := receives A H q + receives B H q

def pairScore (sites : List (Site X)) (A B H : Family X) :=
  (sites.map (credit A B H)).sum

def Respects (A B H : Family X) (q : Site X) :=
  (Matches A H q ∨ Matches B H q) ∧
  (Matches A B q → Matches A H q ∧ Matches B H q)

end
end TripletPareto

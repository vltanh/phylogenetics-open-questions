module

public import TripletPareto.ShapeData

set_option autoImplicit false

@[expose] public section

namespace TripletPareto
noncomputable section
open scoped Classical

variable {r : Nat}

def number : Label r → Nat
  | .inl x => x.val
  | .inr j => 5 + j.val

def Canonical (q : Request r) :=
  number q.1 < number q.2.1 ∧ q.1 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2

def allRequests (r : Nat) : List (Request r) :=
  ((labels r).flatMap fun x => (labels r).flatMap fun y =>
    (labels r).map fun z => (x,y,z)).filter fun q => decide (Canonical q)

def tripletFit (H : Family (Label r)) :=
  ((allRequests r).map (award H)).sum

def copyBlock (i : Fin r) (p : Triple → Bool) : List (Request r) :=
  (validTriples.filter p).map (assign i)

def listed (i : Fin r) : List (Request r) :=
  copyBlock i (fun q => !(anchored q)) ++
  (List.finRange r).flatMap (fun j => copyBlock j anchored) ++ extra r

def collapse (q : Request r) : Triple := (forget q.1,forget q.2.1,forget q.2.2)

def FitBest (H : Family (Label r)) :=
  Laminar H ∧ ∀ K : Family (Label r), Laminar K → tripletFit K ≤ tripletFit H

def tripletStar (r : Nat) : Family (Label r) :=
  fun C => ∀ K, FitBest K → K C

def pairs : Nat → Nat
  | 0 => 0
  | n+1 => n + pairs n

def triples : Nat → Nat
  | 0 => 0
  | n+1 => pairs n + triples n

end
end TripletPareto

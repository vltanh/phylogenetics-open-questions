module

public import TripletPareto.HierarchyData

set_option autoImplicit false

@[expose] public section

namespace TripletPareto
noncomputable section
open scoped Classical

abbrev Row := Triple × Nat

def anchored (q : Triple) : Bool :=
  q.1 == 5 || q.2.1 == 5 || q.2.2 == 5

def pivotRows := weights.filter (fun r => anchored r.1)

def coreRows := weights.filter (fun r => !(anchored r.1))

def mark (t : Tree) (q : Triple) : Bool := decide (Displays t q)

def flag (t : Triple → Bool) (q : Triple) : Nat := if t q then 1 else 0

def gain (rows : List Row) (t : Triple → Bool) :=
  (rows.map fun r => r.2 * flag t r.1).sum

def penalty (r : Row) := 11 * r.2 - flag (mark witness) r.1

def adjusted (t : Triple → Bool) :=
  (pivotRows.map fun r => penalty r * flag t r.1).sum

def missing (t : Triple → Bool) :=
  (pivotRows.map fun r => if t r.1 then 0 else flag (mark witness) r.1).sum

def anchorCross (A B : Mask) :=
  (pivotRows.map fun r => penalty r * if Cross r.1 A B then 1 else 0).sum

def anchorRaw : Tree → Nat
  | .empty => 0
  | .leaf _ => 0
  | .fork l r => anchorRaw l + anchorRaw r + anchorCross (leaves l) (leaves r)

def anchorBounds : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 21, 0, 21, 22, 64, 0, 21, 21, 63, 21, 63, 54, 117,
   0, 21, 21, 63, 21, 63, 54, 117, 32, 74, 74, 137, 74, 137, 126, 210]

def anchorUpper (S : Mask) := anchorBounds[S.val]?.getD 0

def projected {X : Type} (H : Family X) (a : Taxon → X) (q : Triple) :=
  decide (Restricts H a q)

end
end TripletPareto

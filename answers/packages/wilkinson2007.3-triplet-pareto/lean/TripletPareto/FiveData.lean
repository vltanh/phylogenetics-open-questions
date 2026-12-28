module

public import TripletPareto.SmallData
public import TripletPareto.LiftData

set_option autoImplicit false

@[expose] public section

namespace TripletPareto
noncomputable section
open scoped Classical

def fiveA : Tree := .fork (.fork (.fork (.fork (.leaf 0) (.leaf 3)) (.leaf 4)) (.leaf 2)) (.leaf 1)

def fiveB : Tree := .fork (.fork (.leaf 0) (.leaf 4)) (.fork (.leaf 2) (.fork (.leaf 1) (.leaf 3)))

def fiveC : Tree := .fork (.fork (.leaf 0) (.leaf 3)) (.fork (.leaf 2) (.fork (.leaf 1) (.leaf 4)))

def fiveD : Tree := .fork (.fork (.leaf 0) (.leaf 2)) (.fork (.fork (.leaf 1) (.leaf 4)) (.leaf 3))

def fiveV : Tree := .fork (.fork (.fork (.leaf 0) (.leaf 3)) (.fork (.leaf 1) (.leaf 4))) (.leaf 2)

def fiveInputs : List Tree := [fiveA,fiveB,fiveC,fiveD]

def fiveExamples := fiveV :: fiveInputs

def fiveLeaves : List Taxon := [0,1,2,3,4]

def oldOnly (q : Triple) := !(anchored q)

def withoutFive := validTriples.filter oldOnly

def wrap (x : Taxon) : Fin 5 := ⟨x.val % 5,Nat.mod_lt _ (by decide)⟩

def crop (M : Mask) : Cluster (Fin 5) := fun x => has M (original x) = true

def fiveTree (t : Tree) : Family (Fin 5) := fun C => ∃ M ∈ cladeList t, C = crop M

def matchesAt (t : Tree) (H : Family (Fin 5)) (q : Triple) :=
  if Displays t q ∧ Restricts H wrap q then 1 else 0

def matchesInput (t : Tree) (H : Family (Fin 5)) :=
  (withoutFive.map (matchesAt t H)).sum

def fiveScore (H : Family (Fin 5)) := (fiveInputs.map fun t => matchesInput t H).sum

def winsFive (H : Family (Fin 5)) :=
  Laminar H ∧ ∀ K, Laminar K → fiveScore K ≤ fiveScore H

def starFive : Family (Fin 5) := fun C => ∀ H, winsFive H → H C

end
end TripletPareto

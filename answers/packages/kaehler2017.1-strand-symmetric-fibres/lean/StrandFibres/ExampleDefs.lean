module

public import StrandFibres.LabelDefs

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StrandFibres

def initialDNA : DNA → ℝ := ![4/17,8/17,2/17,3/17]

def edgeDNA : Table DNA := fun i j =>
  ![![(7:ℝ),1,1,1], ![1,6,1,2], ![2,1,6,1], ![1,1,1,7]] i j / 10

abbrev Taxa := Fin 3

def cherry : Set Taxa := {x | x ≠ 2}

def trioCommon (x y : Taxa) : Set Taxa :=
  if x = y then {x} else if x ∈ cherry ∧ y ∈ cherry then cherry else Set.univ

def trioPath (C D : Set Taxa) : Table DNA :=
  if C = D then identityTable DNA else
    if C = Set.univ ∧ D ⊆ cherry ∧ D ≠ cherry then serial edgeDNA edgeDNA else edgeDNA

def trioProcess (G : Canopy Taxa) : Process Taxa DNA := ⟨G,initialDNA,trioPath⟩

def trioProbes (C D : Set Taxa) : Prop :=
  (C = Set.univ ∧ D = {2}) ∨ (C = cherry ∧ D = {0})

def trioData (G : Canopy Taxa) : Evidence Taxa DNA :=
  ⟨pairLaw (trioProcess G),tripleLaw (trioProcess G)⟩

end StrandFibres

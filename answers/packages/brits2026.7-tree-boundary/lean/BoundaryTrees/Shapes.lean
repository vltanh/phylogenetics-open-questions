module

public import BoundaryTrees.Network

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {X : Type} [Fintype X] [DecidableEq X]

def tip (anchor x : X) := if x = anchor then univ.erase anchor else ({x} : Finset X)

def supported (Q : Signal X) : Finset (Finset X) := by
  classical
  exact univ.filter (fun s : Finset X => s.Nonempty ∧ splitSpectrum Q s ≠ identity)

def canopy (anchor : X) (Q : Signal X) : Finset (Finset X) :=
  supported Q ∪ univ.image (tip anchor)

def laminar (S : Finset (Finset X)) := ∀ s ∈ S, ∀ t ∈ S, s ⊆ t ∨ t ⊆ s ∨ Disjoint s t

def singletonLabel (x : X) (h : Character) : X → Character := fun u => if u = x then h else 0

def pair (x y : X) (h : Character) : X → Character := singletonLabel x h + singletonLabel y h

abbrev separates (s : Finset X) (x y : X) := ¬(x ∈ s ↔ y ∈ s)

def pendants (u : Finset X → Spectrum) (F : Finset (Finset X)) (x y z : X) : Spectrum :=
  fun h => ∏ s ∈ F, if separates s x y ∧ separates s x z then u s h else 1

def witnessed (Q : Signal X) (a b c d : X) (h : Character) :=
  let q := Q (pair a b h + pair c d h)
  q = Q (pair a b h) * Q (pair c d h) ∨ q = Q (pair a c h) * Q (pair b d h) ∨
   q = Q (pair a d h) * Q (pair b c h)

end
end BoundaryTrees

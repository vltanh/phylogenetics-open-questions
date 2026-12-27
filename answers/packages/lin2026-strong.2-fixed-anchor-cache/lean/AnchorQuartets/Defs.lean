module

public import Mathlib

open scoped BigOperators

namespace AnchorQuartets

public section

@[expose] def anchoredLocations {V : Type} [DecidableEq V] (u : Finset V) (r : V) :
    Finset (Finset V) :=
  ((u.erase r).powersetCard 3).image (insert r)

@[expose] def allowedPairs {V : Type} [DecidableEq V]
    (w : Finset V) (r : V) (collision : Finset (Finset V)) :=
  collision.filter (fun z => z ⊆ w.erase r)

@[expose] def fiber {Ω V : Type} [DecidableEq V] [DecidableEq Ω]
    (event : Finset Ω) (pair : Ω → Finset V) (p : Finset V) : Finset Ω :=
  event.filter (fun ω => pair ω = p)

end

end AnchorQuartets

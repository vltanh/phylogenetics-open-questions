module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

@[expose] public section

namespace PathFibres

def pathInterior {V : Type*} [DecidableEq V] {d : ℕ} (p : Fin (d + 1) → V) : Finset V :=
  ((Finset.univ.erase 0).erase (Fin.last d)).image p

end PathFibres

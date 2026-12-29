module

public import PairwiseBlob.TrekDefs
public import Mathlib

@[expose] public section

noncomputable section

namespace PairwiseBlob.Network

open Finset

variable {α V : Type} [DecidableEq V] {G : DAG V} {N : Model α V}
variable {u v w x y z : V} {P Q R : Finset V} {E F U W : Arcs V}
variable {a b c d : α} {A B Y : Finset α} {l : Lengths V}

/-- Assign free lengths on the internal arcs while holding all other coordinates fixed. -/
def Model.assign (N : Model α V) (base x : Lengths V) : Lengths V := by
  classical
  exact fun e => if N.Internal e then x e else base e

end PairwiseBlob.Network

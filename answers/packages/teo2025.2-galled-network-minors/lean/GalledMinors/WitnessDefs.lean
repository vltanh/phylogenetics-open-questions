module

public import GalledMinors.Defs

@[expose] public section
namespace GalledMinors

section

open Vertex

variable {n : ℕ}

def firstSpine (hn : 0 < n) (i : Fin n) : Fin (slots n) :=
  serial n (i, ⟨0, hn⟩, 0)

instance {n : ℕ} : DecidablePred (Leaf (@Arc n)) := by
  intro v
  unfold Leaf
  infer_instance

instance {n : ℕ} : DecidablePred (Hybrid (@Arc n)) := by
  intro v
  unfold Hybrid Two
  infer_instance

end

end GalledMinors

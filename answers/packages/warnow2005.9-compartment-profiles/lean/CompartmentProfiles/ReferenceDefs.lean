module
public import CompartmentProfiles.Defs

@[expose] public noncomputable section

namespace CompartmentProfiles

open _root_.CompartmentProfiles.Tree

def referenceColumns (j : Bool) (p : Fin 4 × Fin 4) : Bool :=
  if p.2 = 0 then (![j,!j,j,!j] : Fin 4 → Bool) p.1
  else (![false,false,true,true] : Fin 4 → Bool) p.1

def referenceGroup (S : Finset (Fin 4)) (i : Fin 4) : Tree (Fin 4 × Fin 4) :=
  if i ∈ S then fork (fork (leaf (i,0)) (leaf (i,1))) (fork (leaf (i,2)) (leaf (i,3)))
  else leaf (i,0)

def referenceScores (S : Finset (Fin 4)) (t : Fin 3) : ℕ :=
  let g := referenceGroup S
  let T := joinedQuartet (g 0) (g 1) (g 2) (g 3) t
  treeScore (referenceColumns false) T + treeScore (referenceColumns true) T

end CompartmentProfiles

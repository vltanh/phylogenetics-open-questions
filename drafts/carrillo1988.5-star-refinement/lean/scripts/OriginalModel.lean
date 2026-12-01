module
public import StarRefinement.Defs
@[expose] public noncomputable section
namespace OriginalModel
open StarRefinement

def gadget (w : Fin m → List Bool) (i : Fin (2*m+1)) : List Mark :=
  if i.val = 0 then [some false,none] else if h : i.val ≤ m then [none]
  else [some false,none] ++ (w ⟨i.val-(m+1),by omega⟩).map some

theorem gadget_preserved (w : Fin m → List Bool) (i : Fin (2*m+1)) :
    gadget w i = StarRefinement.gadget w i := by
  rfl

end OriginalModel

#print axioms OriginalModel.gadget_preserved

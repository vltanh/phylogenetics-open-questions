module

public import EditRadius.FullSplit

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem node_clean {I : Type} {W X : Word} {A K : Finset ℕ} {T : I → Word}
    {r : ℕ} {z : I → List Event} {J : Finset Start} {ss : List Slot} {xs : List ℕ}
    (mem : ss ∈ listsOf (slotsOf W r K A) r) (p : placed W r J 0 ss xs)
    (h : X = inst W 0 ss xs) (guard : guarded W X A r [] 0 ss xs)
    (i : I) (dist : lev (T i) X ≤ r) (hz : optimumScript W (T i) A (z i))
    (sz : (z i).length ≤ 2*r)
    (away : Disjoint (startKeys xs \ J) ((nodeFor W r z ss J).hits i)) :
    cleanRow (nodeFor W r z ss J) X (T i) r := by
  sorry

end EditRadius

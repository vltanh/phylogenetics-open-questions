module

public import AnchoredCycle.OrderDefs
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace AnchoredCycle.Sparse

def swapped (a b : Bool) (side : Bool) : Fin 4 → ℚ :=
  ![if side then -1 else -2, if a then 2 else -4,
    if side then -2 else -1, if b then 1 else -3]

def ordered (side : Bool) : Fin 4 → ℚ :=
  ![1,2,if side then 3 else 4,if side then 4 else 3]

def breaks (v : Bool → Fin 4 → ℚ) : Prop :=
  ∀ i j k l : Fin 4, [i,j,k,l].Nodup →
    ∃ r : Bool, ¬ alternate (v r i) (v r j) (v r k) (v r l)

def sideCondition (a : Bool) (u v z : ℚ) : Prop :=
  if a then middle u z v else middle z u v

instance (a : Bool) (u v z : ℚ) : Decidable (sideCondition a u v z) := by
  unfold sideCondition
  split <;> infer_instance

end AnchoredCycle.Sparse

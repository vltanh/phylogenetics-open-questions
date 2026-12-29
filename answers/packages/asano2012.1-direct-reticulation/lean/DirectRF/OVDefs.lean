module

public import DirectRF.Defs

@[expose] public section

namespace DirectRF

inductive TestVertex (I J D : Type)
  | origin
  | row (i : I)
  | col (k : D)
  | guard
  | spare
  | leaf (j : J)

open TestVertex

inductive TestArc {I J D : Type} (left : I → D → Bool) (right : J → D → Bool) :
    TestVertex I J D → TestVertex I J D → Prop
  | rowTop (i : I) : TestArc left right origin (row i)
  | leafTop (j : J) : TestArc left right origin (leaf j)
  | topGuard : TestArc left right origin guard
  | topSpare : TestArc left right origin spare
  | rowGuard (i : I) : TestArc left right (row i) guard
  | rowSpare (i : I) : TestArc left right (row i) spare
  | use (i : I) (k : D) : left i k = true → (∃ j, right j k = true) →
      TestArc left right (row i) (col k)
  | send (k : D) (j : J) : right j k = true → (∃ i, left i k = true) →
      TestArc left right (col k) (leaf j)
  | protect (k : D) : (∃ i, left i k = true) → (∃ j, right j k = true) →
      TestArc left right (col k) guard

def FullRow {I J D : Type} (left : I → D → Bool) (right : J → D → Bool) (i : I) : Prop :=
  let R := Relation.ReflTransGen (TestArc left right)
  R (row i) guard ∧ R (row i) spare ∧ ∀ j, R (row i) (leaf j)

end DirectRF

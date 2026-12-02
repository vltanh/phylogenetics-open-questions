module

public import NestedContacts.Model

@[expose] public section

namespace NestedContactsChallenge

open NestedContacts

theorem table_upper (S : Scores) (B : Block) (x y : ℕ) (e f : Boundary)
    (v : Score) (h : Feasible S B x y e f v) :
    v ≤ table S B x y e f := by
  sorry

theorem table_attains (S : Scores) (B : Block) (x y : ℕ) (e f : Boundary)
    (h : table S B x y e f ≠ ⊥) :
    Feasible S B x y e f (table S B x y e f) := by
  sorry

theorem star_projects {A : Type*} {n m : ℕ} (r : Fin n → StarRow A m) (j : Fin n) :
    projection (star r) j = rowPairs (r j) := by
  sorry

end NestedContactsChallenge

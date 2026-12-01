module
public import HigherProjection.Budget
public import HigherProjection.Cost
public section

namespace HigherProjectionChallenge
open HigherProjection
variable {V : Type*}

theorem multiplicity {I} [DecidableEq I] (rows p : Finset I) (d : ℕ) (inside : p ⊆ rows)
    (pair : p.card=2) (two : 2 ≤ d) :
    ((rows.powersetCard d).filter (p ⊆ ·)).card = (rows.card-2).choose (d-2) := by
  exact HigherProjection.multiplicity rows p d inside pair two

theorem tally {I} [DecidableEq I] (rows : Finset I) (d : ℕ) (two : 2≤d)
    (pairs : Finset (Finset I)) (inside : ∀ p ∈ pairs, p ⊆ rows ∧ p.card=2)
    (c : Finset I → ℚ) :
    (∑ t ∈ rows.powersetCard d, part pairs c t) =
      ((rows.card-2).choose (d-2) : ℚ) * ∑ p ∈ pairs,c p := by
  exact HigherProjection.tally rows d two pairs inside c

theorem cap {I} [DecidableEq I] (rows : Finset I) (d : ℕ) (two : 2≤d)
    (pairs : Finset (Finset I)) (inside : ∀ p ∈ pairs, p ⊆ rows ∧ p.card=2)
    (c lower : Finset I → ℚ) (U : ℚ) (hi : ∑ p ∈ pairs,c p ≤ U)
    (lo : ∀ t ∈ rows.powersetCard d, lower t ≤ part pairs c t)
    (target : Finset I) (mem : target ∈ rows.powersetCard d) :
    part pairs c target + ∑ t ∈ (rows.powersetCard d).erase target,lower t ≤
      ((rows.card-2).choose (d-2) : ℚ)*U := by
  exact HigherProjection.cap rows d two pairs inside c lower U hi lo target mem

theorem endpoints (F : List (Clause V)) (b : Bool) : legal F (fun _ => b) := by
  exact HigherProjection.endpoints F b

theorem encoded_iff (F : List (Clause V)) (x : V → Bool) :
    legal F (encode x) ↔ Sat F x := by
  exact HigherProjection.encoded_iff F x

theorem intermediate_iff (F : List (Clause V)) (m : Wire V → Bool) :
    middle F m ↔ ∃! x, Sat F x ∧ m=encode x := by
  exact HigherProjection.intermediate_iff F m

theorem middle_order (F : List (Clause V)) (m n : Wire V → Bool)
    (hm : middle F m) (hn : middle F n) (le : ∀ r, m r=true → n r=true) : m=n := by
  exact HigherProjection.middle_order F m n hm hn le

theorem complete_paths (F : List (Clause V)) (vs : List (Wire V → Bool)) :
    Path F (fun _ => false) vs ↔ vs=[] ∨ ∃ x, Sat F x ∧ vs=[encode x] := by
  exact HigherProjection.complete_paths F vs

theorem alternative_cost [Fintype V] (F : List (Clause V)) (m : Wire V → Bool) (mid : middle F m) :
    twoColumnCost m = 2*(Fintype.card V+1)^2 := by
  exact HigherProjection.alternative_cost F m mid

end HigherProjectionChallenge

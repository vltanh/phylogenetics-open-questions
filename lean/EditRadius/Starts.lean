module

public import EditRadius.Box
public import EditRadius.Visibility
public import EditRadius.Sizes

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem key_tag {xs : List ℕ} {i x : ℕ} (h : (i,x) ∈ startKeys xs) :
    i < xs.length := by
  induction xs with
  | nil => simp [startKeys] at h
  | cons y ys ih =>
    rw [startKeys, mem_insert, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩ | h
    · exact Nat.lt_succ_self _
    exact Nat.lt_succ_of_lt (ih h)

theorem start_bound (xs : List ℕ) : (startKeys xs).card ≤ xs.length := by
  induction xs with
  | nil => simp [startKeys]
  | cons x xs ih =>
    rw [startKeys, List.length_cons]
    exact (card_insert_le ..).trans (Nat.add_le_add_right ih 1)

/-- **Equation 11** (`eq:hits`). Bound on the number of tagged starts mentioned by one row. -/
theorem hits_count (r : ℕ) (z : List Event) (hz : z.length ≤ r) :
    (hitsAt r z).card ≤ hitBound r := by
  rw [hitsAt, card_product, card_range, hitBound]
  apply Nat.mul_le_mul_left
  exact (card_biUnion_le_card_mul _ _ _ fun e _ => around_count ..).trans
    (Nat.mul_le_mul_right _ (z.toFinset_card_le.trans hz))

theorem hits_clear {r i j k : ℕ} {s : List Event} (hk : k < r) (len : j ≤ i+slotLimit r)
    (absent : (k,i) ∉ hitsAt r s) : clearBox r i j s := by
  intro e he
  by_contra! near
  apply absent
  refine mem_product.mpr ⟨mem_range.mpr hk, mem_biUnion.mpr
    ⟨e, List.mem_toFinset.mpr he, ?_⟩⟩
  exact near_mem (by omega) (by omega)

end EditRadius

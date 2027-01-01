module

public import EditRadius.Box
public import EditRadius.Visibility
public import EditRadius.Sizes

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem key_tag {xs : List ℕ} {i x : ℕ} (h : (i,x) ∈ startKeys xs) :
    i < xs.length := by
  sorry

theorem start_bound (xs : List ℕ) : (startKeys xs).card ≤ xs.length := by
  sorry

theorem hits_count (r : ℕ) (z : List Event) (hz : z.length ≤ r) :
    (hitsAt r z).card ≤ hitBound r := by
  sorry

theorem hits_clear {r i j k : ℕ} {s : List Event} (hk : k < r) (len : j ≤ i+slotLimit r)
    (absent : (k,i) ∉ hitsAt r s) : clearBox r i j s := by
  sorry

end EditRadius

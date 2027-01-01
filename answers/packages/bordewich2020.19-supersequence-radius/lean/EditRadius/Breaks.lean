module

public import EditRadius.Blocks

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem first_block {α : Type} {x : α → ℕ} (d : ℕ) {a : α} {v : List α}
    (order : (a::v).Pairwise (fun e f => x e ≤ x f)) :
    ∃ b m u, a::v = m++u ∧ RunOf x d a b m ∧ ∀ e ∈ u, x b + 2*d < x e := by
  sorry

theorem find_block {α : Type} {x : α → ℕ} (d : ℕ) {v : List α}
    (order : v.Pairwise (fun e f => x e ≤ x f)) {c : α} (hc : c ∈ v) :
    ∃ a b l m u, v = l++m++u ∧ c ∈ m ∧ RunOf x d a b m ∧
      (∀ e ∈ l, x e + 2*d < x a) ∧ ∀ e ∈ u, x b + 2*d < x e := by
  sorry

end EditRadius

module

public import EditRadius.Breaks
public import EditRadius.Coupled

@[expose] public noncomputable section

namespace EditRadius

open Finset

def idx (W : Word) (r : ℕ) (d : Duo) := tile W r d.1

theorem private_block {W : Word} {r : ℕ} {v : List Duo} {z : List Event} (ok : coupled W r z v)
    (bad : ∃ d ∈ v, tile W r d.1 ≠ tile W r d.2) :
    ∃ l m u a b, v = l++m++u ∧ 0 < m.length ∧ a ≤ b ∧ b ≤ finalSeg W r ∧
      (∀ d ∈ l, idx W r d+G r < a) ∧
      (∀ d ∈ m, a ≤ idx W r d ∧ idx W r d ≤ b) ∧
      (∀ d ∈ u, b+G r < idx W r d) ∧
      (∀ e ∈ z, tile W r e+G r < a ∨ b+G r < tile W r e) := by
  sorry

end EditRadius

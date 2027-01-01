module

public import EditRadius.Visibility

@[expose] public noncomputable section

namespace EditRadius

open Finset

def follows (W : Word) (r : ℕ) (c d : Duo) :=
  c.1.pos ≤ d.1.pos ∧ c.2.pos ≤ d.2.pos ∧
    cap r (tile W r d.1 - tile W r c.1) = cap r (tile W r d.2 - tile W r c.2) ∧
    cap r (d.1.pos-c.1.pos) = cap r (d.2.pos-c.2.pos)

theorem gap_trans {W : Word} {r : ℕ} {x y z : Duo}
    (h : follows W r x y) (g : follows W r y z) : follows W r x z := by
  sorry

theorem gap_read {W : Word} {r : ℕ} {c d : Duo}
    (h1 : c.1.pos ≤ d.1.pos) (h2 : c.2.pos ≤ d.2.pos)
    (h : shape (partitionGrid W r) r W (some c.1) d.1 =
      shape (partitionGrid W r) r W (some c.2) d.2) :
    follows W r c d := by
  sorry

theorem gap_coord {W : Word} {r : ℕ} {c d : Duo} (h : follows W r c d) :
    (c.1.pos + 6*H r < d.1.pos ∧ c.2.pos + 6*H r < d.2.pos) ∨
      d.1.pos + c.2.pos = d.2.pos + c.1.pos := by
  sorry

theorem gap_segment {W : Word} {r : ℕ} {c d : Duo} (h : follows W r c d) :
    (tile W r c.1 + 4*G r < tile W r d.1 ∧ tile W r c.2 + 4*G r < tile W r d.2) ∨
      tile W r d.1 + tile W r c.2 = tile W r d.2 + tile W r c.1 := by
  sorry

end EditRadius

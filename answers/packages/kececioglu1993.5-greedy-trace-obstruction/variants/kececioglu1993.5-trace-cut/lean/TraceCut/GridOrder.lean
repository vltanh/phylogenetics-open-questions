module

public import TraceCut.GridDefs

@[expose] public section
namespace TraceCut

noncomputable section

open Finset

theorem grid_pairwise (n : ℕ) : GridCompatible n := by
  intro u v x y e f r s
  cases u <;> cases v <;> simp [gridAdj] at e
  all_goals
    cases x <;> cases y <;> simp [gridAdj] at f
  all_goals
    simp [gridRow, gridPlace] at r s ⊢
  all_goals simp_all

theorem grid_reverse {n : ℕ} (u v : Cell n) :
    turnCell (turnCell u) = u ∧
    (gridNext (turnCell v) (turnCell u) ↔ gridNext u v) ∧
    (gridAdj (turnCell u) (turnCell v) ↔ gridAdj u v) ∧
    ((∃ i j, u = .a i ∧ v = .b j) ↔
      (∃ i j, turnCell v = .a i ∧ turnCell u = .b j)) := by
  cases u <;> cases v <;> simp [turnCell, gridNext, gridAdj, eq_comm]

end

end TraceCut

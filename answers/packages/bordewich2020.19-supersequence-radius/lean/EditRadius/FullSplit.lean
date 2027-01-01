module

public import EditRadius.Assemble
public import EditRadius.LayoutOf

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem split_complete {I : Type} {n r : ℕ} {J : Finset Start}
    {W X T : Word} {ss : List Slot} {xs : List ℕ} (t : Track X T n)
    (z : I → List Event) (hp : placed W r J 0 ss xs)
    (h : X = inst W 0 ss xs) (pieces : witnessed t W r J [] 0 ss xs) :
    let N := nodeFor W r z ss J
    ∃ c, SplitAt N.U N.A c univ X T (N.Z c) n := by
  have d := full_description W r z ss J
  obtain ⟨c, hc⟩ := assemble (q := ss.length) (L := []) t d hp h pieces
  have tail := hc c (fun _ _ => rfl)
  have lead := reverse_budget (t.left 0 (Nat.zero_le _))
  have all := SplitAt.cat (disjoint_empty_left _) (.fixed lead) tail
  simp only [initial_all, empty_union, List.take_zero, List.nil_append, List.length_nil,
    List.take_append_drop, Nat.add_sub_of_le (t.lim 0 (Nat.zero_le _)).2] at all
  have hy : placed W r J 0 ss ((greedy W r J 0 ss).getD []) := by
    obtain ⟨ys, eq⟩ := greedy_complete hp
    rw [eq]
    exact greedy_sound eq
  rw [← h, draw_same hp hy (extendCounts c)] at all
  exact ⟨c, all⟩

end EditRadius

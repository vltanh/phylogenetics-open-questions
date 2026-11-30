/- Generic tree/history and heap foundations adapted with attribution from
   disanto2015-coalescent.2-extremal-history-growth, PR #319. -/
import BalancedHistory.Defs

namespace BalancedHistory

theorem leaves_eq_nodes_add_one (t : Tree) : leaves t = nodes t + 1 := by
  induction t with
  | leaf => rfl
  | fork l r ihl ihr => simp only [leaves, nodes, ihl, ihr]; omega

theorem leaves_pos (t : Tree) : 0 < leaves t := by
  rw [leaves_eq_nodes_add_one]
  omega

theorem card_node (t : Tree) : Fintype.card (Node t) = nodes t := by
  induction t with
  | leaf => simp [Node, nodes]
  | fork l r ihl ihr =>
      change Fintype.card (Option (Node l ⊕ Node r)) = _
      simp only [Fintype.card_option, Fintype.card_sum, ihl, ihr, nodes]

theorem above_refl (t : Tree) (u : Node t) : Above t u u := by
  induction t generalizing u with
  | leaf => exact PEmpty.elim u
  | fork l r ihl ihr =>
      rcases u with _ | (u | u)
      · trivial
      · exact ihl u
      · exact ihr u

theorem historyCount_pos (t : Tree) : 0 < historyCount t := by
  have h : IsHistory t id := ⟨above_refl t, fun _ _ huv => huv⟩
  exact Fintype.card_pos_iff.mpr ⟨⟨id, h⟩⟩

theorem history_upper (t : Tree) : historyCount t ≤ (nodes t) ^ (nodes t) := by
  classical
  calc
    historyCount t ≤ Fintype.card (Node t → Node t) := Fintype.card_subtype_le _
    _ = (nodes t) ^ (nodes t) := by simp [card_node]


end BalancedHistory

module

public import EditRadius.Mobile

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem deep_step {W X : Word} {A K : Finset ℕ} {r i : ℕ}
    {l m s : List Event} {u v : Event}
    (h : Tiling W X A K r l i (m++s)) (hw : inside A W)
    (block : RunOf Event.pos (3*H r) u v m) (gap : ∀ e ∈ s, v.pos+6*H r < e.pos)
    (deep : ∀ e ∈ m, ¬boundaryHit W r e) :
    ∃ k, TileStep W X A K r l i m s k := by
  obtain ⟨hl, rest, _⟩ := legal_split.mp (legal_join (Nat.zero_le _) h.iw h.hl h.hs)
  obtain ⟨hm, hs, _⟩ := legal_split.mp rest
  have order : m.Pairwise (fun e f => e.pos ≤ f.pos) :=
    (legal_iff.mp hm).2.imp fun le => (Nat.le_add_right ..).trans le
  obtain ⟨hu, hv, bounds, span⟩ := block.ends
  obtain ⟨lo, hi, per⟩ := interior_tile block order deep
  have uv := (bounds v hv).1
  have start : i+3*H r < u.pos := by
    rcases h.place with zero | before
    · omega
    exact before u (List.mem_append_left _ hu)
  have left : beforeBlock r u.pos l := by
    intro e he
    have le : e.pos ≤ i := (Nat.le_add_right ..).trans ((legal_iff.mp h.hl).1 e he).2.1
    exact (Nat.add_le_add_right le _).trans_lt start
  have right : afterBlock r v.pos s := by
    intro e he
    have := gap e he
    omega
  obtain ⟨box, _, leftRound, _, rightRound, _, _, leftMargin, rightMargin⟩ :=
    round_box per rfl (edge_le ..) lo uv hi
  have fit := frame per rfl (edge_le ..) lo uv hi hl hm hs left bounds right
  refine ⟨_, mobile_step h (h.elig u (List.mem_append_left _ hu)) box fit ?_ ?_
    (List.length_pos_of_mem hu) ?_ hw⟩
  · omega
  · have count : m.length ≤ r := by
      have := h.size
      rw [List.length_append] at this
      omega
    rw [show 2*(3*H r) = 6*H r by omega] at span
    have := Nat.mul_le_mul_left (6*H r) count
    have := per.2.1
    unfold slotLimit
    omega
  · intro e he
    have := gap e he
    omega

end EditRadius

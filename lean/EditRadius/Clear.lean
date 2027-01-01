module

public import EditRadius.Bookends

@[expose] public noncomputable section

namespace EditRadius

open Finset

private theorem split_gap {z : List Event} {i j : ℕ}
    (order : z.Pairwise fun a b => advance a ≤ b.pos)
    (he : ∀ e ∈ z, e.pos < i ∨ j ≤ e.pos) :
    ∃ l u, z = l ++ u ∧ (∀ e ∈ l, e.pos < i) ∧ (∀ e ∈ u, j ≤ e.pos) := by
  induction z with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons a z ih =>
    rw [List.pairwise_cons] at order
    rw [List.forall_mem_cons] at he
    rcases he.1 with before | after
    · obtain ⟨l, u, rfl, hl, hu⟩ := ih order.2 he.2
      exact ⟨a :: l, u, rfl, List.forall_mem_cons.mpr ⟨before, hl⟩, hu⟩
    refine ⟨[], a :: z, rfl, by simp, List.forall_mem_cons.mpr ⟨after, ?_⟩⟩
    have ha : a.pos ≤ advance a := Nat.le_add_right _ _
    exact fun e h => after.trans (ha.trans (order.1 e h))

theorem clear_copy {W : Word} {A : Finset ℕ} {z : List Event} {i j : ℕ}
    (h : i ≤ j) (hw : j ≤ W.length) (hz : legal W.length A 0 z)
    (he : ∀ e ∈ z, e.pos < i ∨ j ≤ e.pos) :
    ∃ y, Stretch W (write 0 W z) i j y ∧ i ≤ y+z.length ∧ y ≤ i+z.length ∧
      (i = 0 → y = 0) ∧
      (j = W.length → (∀ e ∈ z, e.pos < i) → y+(j-i) = (write 0 W z).length) := by
  obtain ⟨l, u, rfl, left, right⟩ := split_gap (legal_iff.mp hz).2 he
  obtain ⟨hl, hu, _⟩ := legal_split.mp hz
  have before : legal i A 0 l := by
    refine legal_restrict hl fun e eIn => ⟨Nat.zero_le _, ?_⟩
    exact (Nat.add_le_add_left (Bool.toNat_le e.read) e.pos).trans (left e eIn)
  have after : legal W.length A j u :=
    legal_restrict hu fun e eIn => ⟨right e eIn, ((legal_iff.mp hu).1 e eIn).2.1⟩
  have band := spot_band le_rfl (h.trans hw) before
  rw [spot_len le_rfl (h.trans hw) before] at band
  refine ⟨_, gap_copy h hw before after, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append]
    omega
  · rw [List.length_append]
    omega
  · intro hi
    subst i
    have empty : l = [] := List.eq_nil_iff_forall_not_mem.mpr fun e eIn =>
      Nat.not_lt_zero _ (left e eIn)
    simp [empty, part, write, sl]
  intro hj allLeft
  subst j
  have empty : u = [] := List.eq_nil_iff_forall_not_mem.mpr fun e eIn =>
    (allLeft e (List.mem_append_right l eIn)).not_ge (h.trans (right e eIn))
  have out : write 0 W l = part W 0 i l ++ sl W i W.length := by
    simpa only [part, sl, List.take_length, List.drop_zero] using
      part_more (Nat.zero_le _) h le_rfl before
  rw [empty, List.append_nil, out, List.length_append, sl_length le_rfl]

end EditRadius

module

public import EditRadius.MovingStage

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem MovingStage.proceed {W : Word} {A : Finset ℕ} {r a b p : ℕ} {z l : List Event}
    {s t : Duo} {m v : List Duo} (g : MovingStage W A r z l m v s t a b p)
    (hz : legal W.length A 0 z) (sz : z.length ≤ 2*r)
    (recursion : ∀ l', Stage W A r z l' v → stays W r z l' v) :
    stays W r z l (m++v) := by
  have src : l++painted (m++v) = l++painted m++painted v := by simp [painted]
  have dst : l++rights (m++v) = l++rights m++rights v := by simp [rights]
  have start := g.base.start
  have goal := g.base.goal
  rw [src] at start
  rw [dst] at goal
  obtain ⟨prefix₁, tail₁, _⟩ := legal_split.mp start
  obtain ⟨prefix₂, tail₂, _⟩ := legal_split.mp goal
  obtain ⟨hl, block₁, _⟩ := legal_split.mp prefix₁
  have block₂ := (legal_split.mp prefix₂).2.1
  unfold stays
  rw [src, dst]
  intro cost
  rcases le_total t.2.pos t.1.pos with left | right
  · have clear (j : ℕ) (hj : j ≤ t.1.pos) : afterBlock r j (painted v) := by
      intro e he
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
      have := (g.far d hd).1
      change j+3*H r < d.1.pos
      omega
    have early : ∀ e ∈ rights m, e.pos ≤ t.1.pos ∧ e.pos ≤ t.2.pos := by
      intro e he
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
      have bound := (g.moving.reach d hd).2.1.2
      exact ⟨bound.trans left, bound⟩
    obtain ⟨_, mid, shift⟩ := shift_block g.moving hl tail₁ block₁ block₂ g.l1 g.l2
      (clear _ le_rfl) (clear _ left) hz sz (by simpa [painted, Nat.add_assoc] using g.base.size)
    have moved := shift cost
    have next := g.suffix (rights m) (by simp [rights]) early mid goal
    exact (recursion _ next (moved.trans cost)).trans moved
  · have clear (j : ℕ) (hj : j ≤ t.2.pos) : afterBlock r j (rights v) := by
      intro e he
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
      have := (g.far d hd).2
      change j+3*H r < d.2.pos
      omega
    have early : ∀ e ∈ painted m, e.pos ≤ t.1.pos ∧ e.pos ≤ t.2.pos := by
      intro e he
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
      have bound := (g.moving.reach d hd).1.2
      exact ⟨bound, bound.trans right⟩
    obtain ⟨mid, _, shift⟩ := shift_block g.moving hl tail₂ block₁ block₂ g.l1 g.l2
      (clear _ right) (clear _ le_rfl) hz sz
      (by simpa [painted, rights, Nat.add_assoc] using g.base.size)
    have next := g.suffix (painted m) (by simp [painted]) early start mid
    have moved := recursion _ next cost
    exact (shift (moved.trans cost)).trans moved

end EditRadius

module

public import FullTripletDP.Settlement

@[expose] public section

namespace FullTripletDP

private theorem cherry_block : LevelTwo 2 0 := by
  let g := Block.fork (1, 0) (1, 0)
  have hs : g.size = 2 := rfl
  have he : g.excess = 0 := by
    have h := fold_gain g
    simpa [g, Block.fold, Frame.value, mixed, mass, pairs, gains, pairMass, Block.margin] using h.symm
  have hc : ∀ u ∈ g.children, u = (1, 0) := by simp [g, Block.children, Block.sides]
  rw [← hs, ← he]
  refine LevelTwo.graft g ⟨by trivial, ?_⟩ ?_
  · intro u hu
    rw [hc u hu, hs]
    decide
  · intro u hu
    rw [hc u hu]
    exact LevelTwo.leaf

theorem link_block (a b c d t : ℕ) :
    (Block.la [] [] (leaves a) (leaves b) (leaves c) (d, t)).size = a + b + c + d ∧
    (Block.la [] [] (leaves a) (leaves b) (leaves c) (d, t)).excess = link a b c d + t := by
  let g := Block.la [] [] (leaves a) (leaves b) (leaves c) (d, t)
  change g.size = _ ∧ g.excess = _
  constructor
  · rw [← fold_size]
    simp [g, Block.fold, Frame.size, leaves_stats]
  · have h := fold_gain g
    have h₀ : mass [] = 0 := rfl
    simp [g, Block.fold, Frame.value, mixed, leaves_stats, Block.margin, h₀] at h
    dsimp [g]
    rw [← h]
    simp only [link, choose2_add]
    ring

theorem chain_realization (n t : ℕ) (h : Chain n t) : LevelTwo n t := by
  induction h with
  | leaf => exact LevelTwo.leaf
  | cherry => exact cherry_block
  | step a b c d t spread pos _ ih =>
      let g := Block.la [] [] (leaves a) (leaves b) (leaves c) (d, t)
      have hc : ∀ u ∈ g.children, u = (1, 0) ∨ u = (d, t) := by
        intro u hu
        simp [g, Block.children, Block.sides, leaves] at hu
        tauto
      obtain ⟨hs, he⟩ := link_block a b c d t
      rw [← hs, ← he]
      refine LevelTwo.graft g ⟨by trivial, ?_⟩ ?_
      · intro u hu
        change 0 < u.1 ∧ u.1 < (Block.la [] [] (leaves a) (leaves b) (leaves c) (d, t)).size
        rw [hs]
        rcases hc u hu with rfl | rfl <;> dsimp <;> omega
      · intro u hu
        rcases hc u hu with rfl | rfl
        · exact LevelTwo.leaf
        · exact ih

/-- At every positive size, a chain attains the maximum over the whole catalogue. -/
theorem level_two_optimum (n : ℕ) (pos : 0 < n) :
    Chain n (best n) ∧ LevelTwo n (best n) ∧ ∀ t, LevelTwo n t → t ≤ best n := by
  have h := best_chain n pos
  exact ⟨h, chain_realization n _ h, level_upper n⟩

/-- Every optimal block has at most one child larger than a leaf.
That child must attain its own optimum. -/
theorem optimizer_shape (g : Block) (ok : g.valid)
    (sub : ∀ u ∈ g.children, LevelTwo u.1 u.2)
    (high : ∀ t, LevelTwo g.size t → t ≤ g.excess) :
    g.margin = 0 ∧ ∃ s d, 0 < s ∧ 0 < d ∧ s + d = g.size ∧
      g.children.Perm (leaves s ++ [(d, best d)]) := by
  have hb : bounded g.size g.children := fun u hu =>
    ⟨(ok.2 u hu).1, (ok.2 u hu).2, level_upper _ _ (sub u hu)⟩
  have hw : g.fold.w ∈ g.fold.bag := by simp [Frame.bag]
  have hp := hb _ ((fold_perm g).mem_iff.mpr hw)
  exact (block_bound g hb).2 (high _ (level_two_optimum _ (by omega)).2.1)

end FullTripletDP

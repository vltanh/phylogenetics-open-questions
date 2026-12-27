import CentroidSOCP.Scalar

noncomputable section
open scoped BigOperators

namespace CentroidSOCP

theorem grid_bounds {I J : Type*} {τ : I → ℝ} {σ : J → ℝ}
    (g : Grid τ σ) (r : Fin (g.n + 1)) : 0 ≤ g.time r ∧ g.time r ≤ 1 := by
  constructor
  · have h := g.increasing.monotone (Fin.zero_le r)
    simpa only [g.first] using h
  · have h := g.increasing.monotone (Fin.le_last r)
    simpa only [g.last] using h

/-- Sorting the finite set of switching times always produces a valid grid. -/
theorem grid_exists {I J : Type*} [Fintype I] [Fintype J]
    (τ : I → ℝ) (σ : J → ℝ)
    (hτ : ∀ i, 0 ≤ τ i ∧ τ i ≤ 1) (hσ : ∀ j, 0 ≤ σ j ∧ σ j ≤ 1) :
    Nonempty (Grid τ σ) := by
  classical
  let s : Finset ℝ := insert 0 (insert 1 (Finset.univ.image τ ∪ Finset.univ.image σ))
  have h0 : (0 : ℝ) ∈ s := by simp [s]
  have h1 : (1 : ℝ) ∈ s := by simp [s]
  have hmem (x : ℝ) (hx : x ∈ s) : 0 ≤ x ∧ x ≤ 1 := by
    simp only [s, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hx
    rcases hx with rfl | rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
    · norm_num
    · norm_num
    · exact hτ i
    · exact hσ j
  have hcard : 0 < s.card := Finset.card_pos.mpr ⟨0, h0⟩
  let n := s.card - 1
  have hn : s.card = n + 1 := by dsimp [n]; omega
  let t : Fin (n + 1) ↪o ℝ := s.orderEmbOfFin hn
  have hrange : ∀ x ∈ s, ∃ r : Fin (n + 1), t r = x := by
    intro x hx
    have : x ∈ Set.range t := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    exact this
  obtain ⟨r0, hr0⟩ := hrange 0 h0
  obtain ⟨r1, hr1⟩ := hrange 1 h1
  have ht0 : t 0 = 0 := by
    apply le_antisymm
    · have h := t.monotone (Fin.zero_le r0)
      simpa only [hr0] using h
    · exact (hmem _ (s.orderEmbOfFin_mem hn 0)).1
  have ht1 : t (Fin.last n) = 1 := by
    apply le_antisymm
    · exact (hmem _ (s.orderEmbOfFin_mem hn (Fin.last n))).2
    · have h := t.monotone (Fin.le_last r1)
      simpa only [hr1] using h
  have hcut (x : ℝ) (hx : x ∈ s) (r : Fin n) :
      t r.succ ≤ x ∨ x ≤ t r.castSucc := by
    obtain ⟨j, rfl⟩ := hrange x hx
    by_cases hj : j ≤ r.castSucc
    · exact Or.inr (t.monotone hj)
    · have hj' : r.succ ≤ j := by
        change r.val + 1 ≤ j.val
        have : ¬ j.val ≤ r.val := hj
        omega
      exact Or.inl (t.monotone hj')
  exact ⟨{
    n := n
    time := t
    first := ht0
    last := ht1
    increasing := t.strictMono
    left_cut := fun r i => hcut (τ i) (by simp [s]) r
    right_cut := fun r j => hcut (σ j) (by simp [s]) r
  }⟩

end CentroidSOCP

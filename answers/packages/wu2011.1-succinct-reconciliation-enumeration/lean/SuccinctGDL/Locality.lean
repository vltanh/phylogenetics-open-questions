import SuccinctGDL.Paths

set_option autoImplicit false

namespace SuccinctGDL.Gene

variable {n : ℕ} (G : Gene n)

theorem children_card_le (v : Fin n) : (G.children v).card ≤ 2 := by
  classical
  by_cases hv : v ∈ G.internal
  · simpa [children, hv] using (Finset.card_le_two (a := G.left v) (b := G.right v))
  · simp [children, hv]

theorem parent_of_child {v c : Fin n} (hc : c ∈ G.children v) : G.parent c = v := by
  classical
  by_cases hv : v ∈ G.internal
  · simp only [children, if_pos hv, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact G.parent_left v hv
    · exact G.parent_right v hv
  · simp [children, hv] at hc

theorem child_ne {v c : Fin n} (hc : c ∈ G.children v) : c ≠ v := by
  classical
  by_cases hv : v ∈ G.internal
  · simp only [children, if_pos hv, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · intro heq
      have := G.left_lt v hv
      rw [heq] at this
      exact (Nat.lt_irrefl _) this
    · intro heq
      have := G.right_lt v hv
      rw [heq] at this
      exact (Nat.lt_irrefl _) this
  · simp [children, hv] at hc

theorem child_of_nonroot {v : Fin n} (hv : v ≠ G.root) : v ∈ G.children (G.parent v) := by
  classical
  obtain ⟨hp, h⟩ := G.child_of_parent v hv
  simpa [children, hp] using h

theorem mem_scope (u v : Fin n) :
    u ∈ G.scope v ↔ u = v ∨ u = G.parent v ∨
      u ∈ G.children v ∨ u ∈ G.children (G.parent v) := by
  classical
  simp [scope, or_assoc]

theorem scope_symmetric {u v : Fin n} (h : u ∈ G.scope v) : v ∈ G.scope u := by
  classical
  rw [G.mem_scope] at h ⊢
  rcases h with h | h | h | h
  · exact Or.inl h.symm
  · by_cases hv : v = G.root
    · have huv : u = v := by simpa [hv, G.root_parent] using h
      exact Or.inl huv.symm
    · exact Or.inr (Or.inr (Or.inl (by simpa [h] using G.child_of_nonroot hv)))
  · exact Or.inr (Or.inl (G.parent_of_child h).symm)
  · have hp : G.parent u = G.parent v := G.parent_of_child h
    by_cases hv : v = G.root
    · exact Or.inr (Or.inl (by simpa [hv, G.root_parent] using hp.symm))
    · exact Or.inr (Or.inr (Or.inr (by simpa [hp] using G.child_of_nonroot hv)))

/-- The dynamic repair set has size at most five, irrespective of tree sizes. -/
theorem scope_card_le_five (u : Fin n) : (G.scope u).card ≤ 5 := by
  classical
  by_cases hu : u = G.root
  · have heq : G.scope u = insert u (G.children u) := by
      simp [scope, hu, G.root_parent]
    rw [heq]
    have hc := G.children_card_le u
    have hi := Finset.card_insert_le u (G.children u)
    omega
  · have hmem : u ∈ G.children (G.parent u) := G.child_of_nonroot hu
    have heq : G.scope u = insert (G.parent u)
        (G.children u ∪ G.children (G.parent u)) := by
      apply Finset.insert_eq_of_mem
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hmem)
    rw [heq]
    have hc := G.children_card_le u
    have hp := G.children_card_le (G.parent u)
    have hi := Finset.card_insert_le (G.parent u)
      (G.children u ∪ G.children (G.parent u))
    have hh := Finset.card_union_le (G.children u) (G.children (G.parent u))
    omega

theorem duplication_congr {f g : Fin n → Path} {v : Fin n}
    (hv : f v = g v) (hc : ∀ c ∈ G.children v, f c = g c) :
    G.duplication f v = G.duplication g v := by
  classical
  by_cases hi : v ∈ G.internal
  · have hl : f (G.left v) = g (G.left v) := hc _ (by simp [children, hi])
    have hr : f (G.right v) = g (G.right v) := hc _ (by simp [children, hi])
    simp [duplication, hi, hv, hl, hr]
  · simp [duplication, hi]

theorem score_congr (w : Fin n → ℕ) {f g : Fin n → Path} {v : Fin n}
    (hv : f v = g v) (hc : ∀ c ∈ G.children v, f c = g c) :
    G.score w f v = G.score w g v := by
  rw [score, score, G.duplication_congr hv hc]

theorem duplication_update_outside (f : Fin n → Path) (u v : Fin n) (a : Path)
    (hv : v ≠ u) (hp : v ≠ G.parent u) :
    G.duplication (Function.update f u a) v = G.duplication f v := by
  classical
  apply G.duplication_congr
  · simp [hv]
  · intro c hc
    have hcu : c ≠ u := by
      intro hcu
      have hh := G.parent_of_child hc
      rw [hcu] at hh
      exact hp hh.symm
    simp [hcu]

/-- Exact full-cost change is computed at just the edited vertex and its parent. -/
theorem cost_change_eq_increment (w : Fin n → ℕ) (f : Fin n → Path) (u : Fin n) :
    G.cost w (raised f u) - G.cost w f = G.increment w f u := by
  classical
  rw [cost, cost, ← Finset.sum_sub_distrib]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro v _ hv
  have hne : v ≠ u ∧ v ≠ G.parent u := by
    simpa [changedScores] using hv
  have heq := G.duplication_update_outside f u v (up (f u)) hne.1 hne.2
  simp [score, raised, heq]

theorem score_scope (u v : Fin n) (hv : v ∈ G.changedScores u) :
    v ∈ G.scope u ∧ ∀ c ∈ G.children v, c ∈ G.scope u := by
  classical
  simp only [changedScores, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with hv | hv
  · subst v
    constructor
    · simp [scope]
    · intro c hc
      exact (G.mem_scope c u).2 (Or.inr (Or.inr (Or.inl hc)))
  · subst v
    constructor
    · simp [scope]
    · intro c hc
      exact (G.mem_scope c u).2 (Or.inr (Or.inr (Or.inr hc)))

theorem increment_congr (w : Fin n → ℕ) {f g : Fin n → Path} (u : Fin n)
    (h : ∀ x ∈ G.scope u, f x = g x) :
    G.increment w f u = G.increment w g u := by
  classical
  have hu : f u = g u := h u (by simp [scope])
  have hu' : ∀ x ∈ G.scope u, raised f u x = raised g u x := by
    intro x hx
    by_cases hxu : x = u
    · simp [raised, hxu, hu]
    · simp [raised, hxu, h x hx]
  apply Finset.sum_congr rfl
  intro v hv
  obtain ⟨hv', hc⟩ := G.score_scope u v hv
  rw [G.score_congr w (hu' v hv') (fun c hc' => hu' c (hc c hc')),
      G.score_congr w (h v hv') (fun c hc' => h c (hc c hc'))]

theorem key_congr (w : Fin n → ℕ) {f g : Fin n → Path} (u : Fin n)
    (h : ∀ x ∈ G.scope u, f x = g x) : G.key w f u = G.key w g u := by
  classical
  have hu : f u = g u := h u (by simp [scope])
  have hp : f (G.parent u) = g (G.parent u) := h _ (by simp [scope])
  have hl : G.CanRaise f u ↔ G.CanRaise g u := by simp [CanRaise, hu, hp]
  simp only [key, hl, G.increment_congr w u h]

/-- Arbitrary one-coordinate replacements leave every remote candidate unchanged.
This applies to forward moves and undo moves and contains no budget hypothesis. -/
theorem key_update_outside (w : Fin n → ℕ) (f : Fin n → Path)
    (u v : Fin n) (a : Path) (hv : v ∉ G.scope u) :
    G.key w (Function.update f u a) v = G.key w f v := by
  classical
  apply G.key_congr
  intro x hx
  have hxu : x ≠ u := by
    intro hxu
    rw [hxu] at hx
    exact hv (G.scope_symmetric hx)
  simp [hxu]

/-- Five point repairs restore the entire candidate index after any edit. -/
theorem repairedKeys_eq (w : Fin n → ℕ) (f : Fin n → Path)
    (u : Fin n) (a : Path) :
    G.repairedKeys w f (Function.update f u a) u =
      G.key w (Function.update f u a) := by
  classical
  funext v
  by_cases hv : v ∈ G.scope u
  · simp [repairedKeys, hv]
  · simp [repairedKeys, hv, G.key_update_outside w f u v a hv]

end SuccinctGDL.Gene

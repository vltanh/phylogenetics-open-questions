import TwoCard.Lift

namespace TwoCard

theorem pair_eq_cases {a b c d : ℕ} (hab : a ≠ b) (hcd : c ≠ d)
    (h : ({a, b} : Finset ℕ) = {c, d}) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : a ∈ ({c, d} : Finset ℕ) := h ▸ (by simp)
  have hb : b ∈ ({c, d} : Finset ℕ) := h ▸ (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  aesop

theorem edge_on_pair {a b c d : ℕ} (hab : a ≠ b) (hcd : c ≠ d)
    (h : ({a, b} : Finset ℕ) = {c, d}) : edge c d a b = 1 := by
  rcases pair_eq_cases hab hcd h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [edge, delta, hcd, eq_comm]

theorem edge_off_pair {a b c d : ℕ} (hab : a ≠ b) (hcd : c ≠ d)
    (h : ({a, b} : Finset ℕ) ≠ {c, d}) : edge c d a b = 0 := by
  by_cases hac : a = c <;> by_cases had : a = d <;>
    by_cases hbc : b = c <;> by_cases hbd : b = d <;>
    simp_all [edge, delta, Finset.pair_comm]

theorem insertEdge_swap (C : Graph) (a b p x : ℕ) :
    insertEdge C a b p x = insertEdge C b a p x := by
  apply Graph.ext rfl
  intro u v
  simp only [insertEdge, edge]
  ring

theorem insertEdge_of_pair_eq (C : Graph) {a b c d p x : ℕ}
    (hab : a ≠ b) (hcd : c ≠ d) (h : ({a, b} : Finset ℕ) = {c, d}) :
    insertEdge C a b p x = insertEdge C c d p x := by
  rcases pair_eq_cases hab hcd h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact insertEdge_swap C d c p x

/-- Exhaustive classification of the edges of a one-leaf card.
This is the finite representation bridge used in reconstruction. -/
theorem insertion_edge_cases {C : Graph} {c d q y a b p x : ℕ}
    (hc : Simple C) (g : EdgeInsertion C c d q y)
    (h : EdgeInsertion (insertEdge C c d q y) a b p x) :
    (a ∈ C.vertices ∧ b ∈ C.vertices ∧ C.arc a b = 1 ∧
      ({a, b} : Finset ℕ) ≠ {c, d}) ∨
    ({a, b} : Finset ℕ) = {q, c} ∨
    ({a, b} : Finset ℕ) = {q, d} ∨
    ({a, b} : Finset ℕ) = {q, y} := by
  have ha : a ∈ C.vertices ∨ a = q ∨ a = y := by
    simpa [insertEdge] using h.a_mem
  have hb : b ∈ C.vertices ∨ b = q ∨ b = y := by
    simpa [insertEdge] using h.b_mem
  have hsym := insertion_symmetric hc.2.1 c d q y
  have hp := (inserted_neighbourhoods hc.1 g).2.2.2
  have hy := (inserted_neighbourhoods hc.1 g).1.2.2.2
  have old_ne : ∀ v ∈ C.vertices, v ≠ q ∧ v ≠ y := by
    intro v hv
    exact ⟨fun he => g.p_fresh (he ▸ hv), fun he => g.x_fresh (he ▸ hv)⟩
  have at_parent : ∀ v ∈ C.vertices,
      (insertEdge C c d q y).arc q v = 1 → v = c ∨ v = d := by
    intro v hv he
    rw [hp] at he
    by_contra hn
    simp only [not_or] at hn
    simp [delta, (old_ne v hv).2, hn.1, hn.2] at he
  rcases ha with ha | rfl | rfl
  · rcases hb with hb | rfl | rfl
    · have hz : (insertEdge C c d q y).arc a b = C.arc a b - edge c d a b := by
        simp [insertEdge, edge, delta, (old_ne a ha).1, (old_ne b hb).1]
      have hneq : ({a, b} : Finset ℕ) ≠ {c, d} := by
        intro he
        have hz' := edge_on_pair h.ends_ne g.ends_ne he
        have hle := (hc.2.2.1 a b).2
        have hpresent := h.edge_present
        rw [hz, hz'] at hpresent
        omega
      have hab : C.arc a b = 1 := by
        have hpresent := h.edge_present
        rw [hz, edge_off_pair h.ends_ne g.ends_ne hneq] at hpresent
        simpa using hpresent
      exact Or.inl ⟨ha, hb, hab, hneq⟩
    · have he := at_parent a ha ((hsym q a).trans h.edge_present)
      rcases he with rfl | rfl
      · exact Or.inr (Or.inl (Finset.pair_comm c q))
      · exact Or.inr (Or.inr (Or.inl (Finset.pair_comm d q)))
    · have he := (hsym y a).trans h.edge_present
      rw [hy] at he
      simp [delta, (old_ne a ha).1] at he
  · rcases hb with hb | rfl | rfl
    · rcases at_parent b hb h.edge_present with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · exact (h.ends_ne rfl).elim
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rcases hb with hb | rfl | rfl
    · have he := h.edge_present
      rw [hy] at he
      simp [delta, (old_ne b hb).1] at he
    · exact Or.inr (Or.inr (Or.inr (Finset.pair_comm y q)))
    · exact (h.ends_ne rfl).elim

theorem independent_insertions_commute (C : Graph) (a b c d p q x y : ℕ) :
    insertEdge (insertEdge C c d q y) a b p x =
      insertEdge (insertEdge C a b p x) c d q y := by
  apply Graph.ext
  · ext v
    simp [insertEdge, or_assoc, or_left_comm, or_comm]
  · intro u v
    simp only [insertEdge]
    ring

theorem half_left_switch (C : Graph) (c d p q x y : ℕ) :
    insertEdge (insertEdge C c d q y) q c p x =
      insertEdge (insertEdge C c d p x) p d q y := by
  apply Graph.ext
  · ext v
    simp [insertEdge, or_assoc, or_left_comm, or_comm]
  · intro u v
    simp only [insertEdge, edge]
    ring

theorem half_right_switch (C : Graph) (c d p q x y : ℕ) :
    insertEdge (insertEdge C c d q y) q d p x =
      insertEdge (insertEdge C c d p x) c p q y := by
  apply Graph.ext
  · ext v
    simp [insertEdge, or_assoc, or_left_comm, or_comm]
  · intro u v
    simp only [insertEdge, edge]
    ring

theorem pendant_switch (C : Graph) (c d p q x y : ℕ) :
    insertEdge (insertEdge C c d q y) q y p x =
      insertEdge (insertEdge C c d q x) q x p y := by
  apply Graph.ext
  · ext v
    simp [insertEdge, or_assoc, or_left_comm, or_comm]
  · intro u v
    simp only [insertEdge, edge]
    ring

end TwoCard

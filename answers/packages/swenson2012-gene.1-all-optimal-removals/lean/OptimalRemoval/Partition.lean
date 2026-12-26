import OptimalRemoval.Witness

namespace OptimalRemoval
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {M : Model α β} {U E P : Finset α} {k : ℕ}

theorem mem_candidates (D : Finset α) :
    D ∈ candidates M U k E P ↔
      D ⊆ U ∧ D.card = k ∧ Feasible M U D ∧ E ⊆ D ∧ Disjoint D P := by
  classical
  simp [candidates]

theorem candidates_partition (w : NADWitness M (U \ E)) :
    candidates M U k E P =
      candidates M U k (insert w.a E) P ∪
        candidates M U k (insert w.b E) (insert w.a P) ∪
        candidates M U k (insert w.c E) (insert w.b (insert w.a P)) := by
  classical
  ext D
  have hit : D ∈ candidates M U k E P → w.a ∈ D ∨ w.b ∈ D ∨ w.c ∈ D := by
    intro h
    rcases (mem_candidates D).mp h with ⟨_, _, hD, hED, _⟩
    exact witness_must_be_hit w hED hD
  simp only [mem_candidates] at hit
  simp only [Finset.mem_union, mem_candidates, Finset.insert_subset_iff,
    Finset.disjoint_insert_right]
  tauto

theorem candidate_branches_disjoint (w : NADWitness M (U \ E)) :
    Disjoint (candidates M U k (insert w.a E) P)
      (candidates M U k (insert w.b E) (insert w.a P)) ∧
    Disjoint
      (candidates M U k (insert w.a E) P ∪
        candidates M U k (insert w.b E) (insert w.a P))
      (candidates M U k (insert w.c E) (insert w.b (insert w.a P))) := by
  classical
  constructor
  · apply Finset.disjoint_left.mpr
    intro D h₁ h₂
    simp only [mem_candidates, Finset.insert_subset_iff,
      Finset.disjoint_insert_right] at h₁ h₂
    tauto
  · apply Finset.disjoint_left.mpr
    intro D h₁ h₂
    simp only [Finset.mem_union, mem_candidates, Finset.insert_subset_iff,
      Finset.disjoint_insert_right] at h₁ h₂
    tauto

theorem candidate_count_recurrence (w : NADWitness M (U \ E)) :
    (candidates M U k E P).card =
      (candidates M U k (insert w.a E) P).card +
        (candidates M U k (insert w.b E) (insert w.a P)).card +
        (candidates M U k (insert w.c E) (insert w.b (insert w.a P))).card := by
  classical
  obtain ⟨h₁, h₂⟩ := candidate_branches_disjoint (k := k) (P := P) w
  rw [candidates_partition w, Finset.card_union_of_disjoint h₂,
    Finset.card_union_of_disjoint h₁]

theorem candidates_zero (hE : E ⊆ U) (hk : E.card = k) :
    candidates M U k E P = terminal M U E P := by
  classical
  ext D
  simp only [mem_candidates, terminal, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hDU, hDk, hD, hED, hDP⟩
    have hEq : E = D := Finset.eq_of_subset_of_card_le hED (by omega)
    exact ⟨hEq.symm, hD, hDP⟩
  · rintro ⟨rfl, hD, hDP⟩
    exact ⟨hE, hk, hD, by intro x hx; exact hx, hDP⟩

theorem candidates_conflict (hEP : ¬ Disjoint E P) :
    candidates M U k E P = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro D hD
  rcases (mem_candidates D).mp hD with ⟨_, _, _, hED, hDP⟩
  exact hEP (hDP.mono_left hED)

end OptimalRemoval

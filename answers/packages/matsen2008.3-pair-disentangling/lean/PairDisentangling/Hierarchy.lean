import PairDisentangling.Defs

namespace PairDisentangling

theorem decoded_clade_eq_lca {α : Type*} [Fintype α] [DecidableEq α]
    (H : Hierarchy α) (a b : α) : decodedClade (rootedTriple H) a b = H.lca a b := by
  classical
  ext c
  simp only [decodedClade, Finset.mem_filter, Finset.mem_univ, true_and,
    rootedTriple, not_not]
  constructor
  · rintro (hca | hcb | hc)
    · simpa only [hca] using H.left_mem a b
    · simpa only [hcb] using H.right_mem a b
    · exact hc
  · exact fun hc => Or.inr (Or.inr hc)

theorem cluster_realized {α : Type*} [Fintype α] [DecidableEq α]
    (H : Hierarchy α) (C : Finset α) (hC : C ∈ H.clusters) (hc : 2 ≤ C.card) :
    ∃ a b : α, a ≠ b ∧ H.lca a b = C := by
  obtain ⟨U, hU, V, hV, hu, hv, hd, hUV⟩ := H.split C hC hc
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  have hab : a ≠ b := by
    intro he
    exact Finset.disjoint_left.mp hd ha (by simpa only [he] using hb)
  have haC : a ∈ C := hUV ▸ Finset.mem_union_left V ha
  have hbC : b ∈ C := hUV ▸ Finset.mem_union_right U hb
  have hsub : H.lca a b ⊆ C := H.lca_min a b C hC haC hbC
  have hUsub : U ⊆ H.lca a b := by
    rcases H.laminar U hU (H.lca a b) (H.lca_mem a b) with h | h | h
    · exact h
    · exact False.elim (Finset.disjoint_left.mp hd (h (H.right_mem a b)) hb)
    · exact False.elim (Finset.disjoint_left.mp h ha (H.left_mem a b))
  have hVsub : V ⊆ H.lca a b := by
    rcases H.laminar V hV (H.lca a b) (H.lca_mem a b) with h | h | h
    · exact h
    · exact False.elim (Finset.disjoint_left.mp hd ha (h (H.left_mem a b)))
    · exact False.elim (Finset.disjoint_left.mp h hb (H.right_mem a b))
  refine ⟨a, b, hab, Finset.Subset.antisymm hsub ?_⟩
  rw [← hUV]
  exact Finset.union_subset hUsub hVsub

theorem hierarchy_recovered {α : Type*} [Fintype α] [DecidableEq α]
    (H : Hierarchy α) : decodedHierarchy (rootedTriple H) = H.clusters := by
  classical
  ext C
  simp only [decodedHierarchy, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, Finset.mem_filter, true_and]
  constructor
  · rintro (⟨a, rfl⟩ | ⟨⟨a,b⟩, hab, rfl⟩)
    · exact H.singleton_mem a
    · rw [decoded_clade_eq_lca]
      exact H.lca_mem a b
  · intro hC
    by_cases hc : 2 ≤ C.card
    · obtain ⟨a, b, hab, he⟩ := cluster_realized H C hC hc
      exact Or.inr ⟨(a,b), hab, (decoded_clade_eq_lca H a b).trans he⟩
    · have hne : C ≠ ∅ := by
        intro he
        exact H.empty_not_mem (he ▸ hC)
      have hpos : 0 < C.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      have hcard : C.card = 1 := by omega
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
      exact Or.inl ⟨a, rfl⟩

/-- Equality of the observed rooted triple relations recovers all clades. -/
theorem rooted_triples_identify {α : Type*} [Fintype α] [DecidableEq α]
    (H K : Hierarchy α)
    (he : ∀ a b c, rootedTriple H a b c ↔ rootedTriple K a b c) :
    H.clusters = K.clusters := by
  have hr : rootedTriple H = rootedTriple K := by
    funext a b c
    exact propext (he a b c)
  rw [← hierarchy_recovered H, hr, hierarchy_recovered K]

end PairDisentangling

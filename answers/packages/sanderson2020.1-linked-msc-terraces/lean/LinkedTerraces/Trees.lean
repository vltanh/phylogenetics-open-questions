import LinkedTerraces.Cones

noncomputable section
open Set Filter
open scoped BigOperators Topology
namespace LinkedTerraces

variable {α R : Type*} [Fintype α] [DecidableEq α] [Fintype R]

theorem exists_mrca (T : Hierarchy α) {U : Finset α} (hU : U.Nonempty) :
    ∃ C, IsMRCA T U C := by
  classical
  let choices := T.clusters.filter (fun C => U ⊆ C)
  have hne : choices.Nonempty := by
    refine ⟨Finset.univ, ?_⟩
    exact Finset.mem_filter.2 ⟨T.root_mem, Finset.subset_univ U⟩
  obtain ⟨C, hC, hmin⟩ := choices.exists_min_image Finset.card hne
  have hCm : C ∈ T.clusters := (Finset.mem_filter.1 hC).1
  have hUC : U ⊆ C := (Finset.mem_filter.1 hC).2
  refine ⟨C, hCm, hUC, ?_⟩
  intro D hD hUD
  rcases T.laminar C hCm D hD with hCD | hDC | hdis
  · exact hCD
  · have hdcard := hmin D (Finset.mem_filter.2 ⟨hD, hUD⟩)
    have he : D = C := Finset.eq_of_subset_of_card_le hDC hdcard
    simpa only [he] using Finset.Subset.refl C
  · obtain ⟨u, hu⟩ := hU
    exact False.elim (Finset.disjoint_left.1 hdis (hUC hu) (hUD hu))

theorem mrca_spec (T : Hierarchy α) {U : Finset α} (hU : U.Nonempty) :
    IsMRCA T U (mrca T U) := by
  classical
  have hex := exists_mrca T hU
  simp only [mrca, dif_pos hex]
  exact Classical.choose_spec hex

theorem mrca_unique (T : Hierarchy α) {U C D : Finset α}
    (hC : IsMRCA T U C) (hD : IsMRCA T U D) : C = D := by
  exact Finset.Subset.antisymm (hC.2.2 D hD.1 hD.2.1) (hD.2.2 C hC.1 hC.2.1)

/-- Actual ancestral path membership equals the clade-separation incidence predicate. -/
theorem separates_iff_path (T : Hierarchy α) (a b c : α) (e : InternalEdge T) :
    separates e.val a b c ↔ onTriplePath T a b c e := by
  classical
  have hp := mrca_spec T (Finset.insert_nonempty a {b})
  have ht := mrca_spec T (Finset.insert_nonempty a {b, c})
  have ha : a ∈ mrca T {a, b} := hp.2.1 (by simp)
  have hb : b ∈ mrca T {a, b} := hp.2.1 (by simp)
  have hc : c ∈ mrca T {a, b, c} := ht.2.1 (by simp)
  constructor
  · rintro ⟨hae, hbe, hce⟩
    have hpair : ({a, b} : Finset α) ⊆ e.val := by simp [Finset.insert_subset_iff, hae, hbe]
    refine ⟨hp.2.2 e.val e.property.1 hpair, ?_⟩
    have hesub : e.val ⊆ mrca T {a, b, c} := by
      rcases T.laminar e.val e.property.1 _ ht.1 with h | h | h
      · exact h
      · exact False.elim (hce (h hc))
      · exact False.elim (Finset.disjoint_left.1 h hae (ht.2.1 (by simp)))
    apply Finset.ssubset_iff_subset_ne.2
    refine ⟨hesub, ?_⟩
    intro he
    exact hce (he.symm ▸ hc)
  · rintro ⟨hpair, hstrict⟩
    refine ⟨hpair ha, hpair hb, ?_⟩
    intro hce
    have htriple : ({a, b, c} : Finset α) ⊆ e.val := by
      simp [Finset.insert_subset_iff, hpair ha, hpair hb, hce]
    exact (not_le_of_gt hstrict) (ht.2.2 e.val e.property.1 htriple)

theorem tree_path_incidence (T : Hierarchy α) (a b c : R → α)
    (length : InternalEdge T → ℝ) (i : R) :
    triplePathLength T (a i) (b i) (c i) length =
      (tripleIncidence T a b c).mulVec length i := by
  classical
  unfold triplePathLength Matrix.mulVec dotProduct tripleIncidence
  apply Finset.sum_congr rfl
  intro e he
  simp only [← separates_iff_path T]
  split_ifs <;> simp

theorem tree_incidence_binary (T : Hierarchy α) (a b c : R → α) :
    Binary (tripleIncidence T a b c) := by
  classical
  intro i e
  by_cases h : separates e.val (a i) (b i) (c i)
  · exact Or.inr (by simp [tripleIncidence, h])
  · exact Or.inl (by simp [tripleIncidence, h])

theorem separating_clade_is_edge (T : Hierarchy α) {a b c : α} (hab : a ≠ b)
    {C : Finset α} (hC : C ∈ T.clusters) (hs : separates C a b c) :
    ∃ e : InternalEdge T, e.val = C := by
  have hsub : ({a, b} : Finset α) ⊆ C := by simp [Finset.insert_subset_iff, hs.1, hs.2.1]
  have hcard : 2 ≤ C.card := by simpa [hab] using Finset.card_le_card hsub
  have hroot : C ≠ Finset.univ := by intro he; exact hs.2.2 (he.symm ▸ Finset.mem_univ c)
  exact ⟨⟨C, hC, hcard, hroot⟩, rfl⟩

theorem resolved_row_visible (T : Hierarchy α) (a b c : R → α)
    (hab : ∀ i, a i ≠ b i)
    (hdisplay : ∀ i, ∃ C ∈ T.clusters, separates C (a i) (b i) (c i)) :
    ∀ i, ∃ e, tripleIncidence T a b c i e = 1 := by
  classical
  intro i
  obtain ⟨C, hC, hs⟩ := hdisplay i
  obtain ⟨e, he⟩ := separating_clade_is_edge T (hab i) hC hs
  exact ⟨e, by simp [tripleIncidence, he, hs]⟩

/-- The complete anchor-pair cover forces the actual anchor cherry; it is not a normal-form axiom. -/
theorem anchor_pair_clade (T : Hierarchy α) {a b : α}
    (hcover : ∀ c, c ≠ a → c ≠ b →
      ∃ C ∈ T.clusters, separates C a b c) : {a, b} ∈ T.clusters := by
  have hp := mrca_spec T (Finset.insert_nonempty a {b})
  have he : mrca T {a, b} = ({a, b} : Finset α) := by
    apply Finset.Subset.antisymm
    · intro c hc
      by_cases hca : c = a
      · simp [hca]
      by_cases hcb : c = b
      · simp [hcb]
      obtain ⟨C, hC, hs⟩ := hcover c hca hcb
      have hsub : ({a, b} : Finset α) ⊆ C := by simp [Finset.insert_subset_iff, hs.1, hs.2.1]
      exact False.elim (hs.2.2 ((hp.2.2 C hC hsub) hc))
    · exact hp.2.1
  exact he ▸ hp.1

theorem anchor_ancestors_chain (T : Hierarchy α) {a : α} {C D : Finset α}
    (hC : C ∈ T.clusters) (hD : D ∈ T.clusters) (haC : a ∈ C) (haD : a ∈ D) :
    C ⊆ D ∨ D ⊆ C := by
  rcases T.laminar C hC D hD with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact False.elim (Finset.disjoint_left.1 h haC haD)

end LinkedTerraces

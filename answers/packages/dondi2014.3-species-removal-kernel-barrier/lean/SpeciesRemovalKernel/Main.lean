import SpeciesRemovalKernel.Gadgets

namespace SpeciesRemovalKernel
open Tree
variable {n : ℕ}

/-- The background species block contains every non-anchor taxon and each
wrapper contains the anchor, so the constructed gene input has the full
species label set before any repair is made. -/
theorem support_gene (F : Formula n) : support (gene F) = Finset.univ := by
  have hw : support (wrap (baseSpecies n)) = Finset.univ := by
    ext x
    by_cases hx : x = h <;> simp [wrap, support, hx]
  have hm : wrap (baseSpecies n) ∈ (blocks F).map wrap :=
    List.mem_map.mpr ⟨baseSpecies n, by simp [blocks], rfl⟩
  apply Finset.eq_univ_of_forall
  intro x
  exact support_combine_contains hm (by rw [hw]; exact Finset.mem_univ x)

theorem gene_forces (F : Formula n) (D : Finset (Taxon n)) (hf : Feasible F D) :
    ∀ i, pos i ∈ D ∨ neg i ∈ D := by
  intro i
  have ht : variableBlock i ∈ blocks F := by simp [blocks]
  exact variable_forces i D hf.1
    (md_subtree (subtree_keep (block_in_gene F ht) _) hf.2)

theorem feasible_canonical (F : Formula n) (D : Finset (Taxon n))
    (hf : Feasible F D) : D = deletions (decode D) :=
  forced_deletions hf.1 (gene_forces F D hf)

/-- The actual constructed gene tree tests exactly the input CNF formula. -/
theorem gene_assignment_iff (F : Formula n) (σ : Fin n → Bool) :
    MD (species n) (keep (gene F) (survivors (deletions σ))) ↔ Satisfies F σ := by
  let K := survivors (deletions σ)
  have ha : a ∈ K := by simp [K, survivors, a]
  have hb : b ∈ K := by simp [K, survivors, b]
  have hc : c ∈ K := by simp [K, survivors, c]
  have hd : d ∈ K := by simp [K, survivors, d]
  have hh : h ∈ K := by simp [K, survivors, h]
  constructor
  · intro hm C hC
    have ht : clauseBlock C ∈ blocks F := by
      simp only [blocks, List.mem_cons, List.mem_append, List.mem_map]
      exact Or.inr (Or.inr ⟨C, hC, rfl⟩)
    have hmC : MD (species n) (keep (clauseBlock C) K) :=
      md_subtree (subtree_keep (block_in_gene F ht) K) hm
    exact (clause_survival_iff C σ).mp ((clause_test C K ha hb hc hd).mp hmC)
  · intro hs
    have hmblocks : ∀ t ∈ blocks F, MD (species n) (keep t K) := by
      intro t ht
      simp only [blocks, List.mem_cons, List.mem_append, List.mem_ofFn, List.mem_map] at ht
      rcases ht with rfl | (⟨i,rfl⟩ | ⟨C,hC,rfl⟩)
      · exact md_keep_subtree _ _ base_subtree
      · exact variable_assignment i σ
      · exact (clause_test C K ha hb hc hd).mpr ((clause_survival_iff C σ).mpr (hs C hC))
    change MD (species n) (keep (combine ((blocks F).map wrap)) K)
    rw [keep_combine]
    apply md_combine_shared (x := h)
    · intro u hu
      rcases List.mem_map.mp hu with ⟨v,hv,rfl⟩
      rcases List.mem_map.mp hv with ⟨t,ht,rfl⟩
      exact wrap_kept (block_support_base F ht) hh (hmblocks t ht)
    · intro u hu
      rcases List.mem_map.mp hu with ⟨v,hv,rfl⟩
      rcases List.mem_map.mp hv with ⟨t,ht,rfl⟩
      exact wrap_shared hh

theorem assignment_feasible_iff (F : Formula n) (σ : Fin n → Bool) :
    Feasible F (deletions σ) ↔ Satisfies F σ := by
  simp only [Feasible, card_deletions, le_refl, true_and, gene_assignment_iff]

/-- Every feasible repair is a unique truth assignment; padding never changes. -/
theorem feasible_iff (F : Formula n) (D : Finset (Taxon n)) :
    Feasible F D ↔ D = deletions (decode D) ∧ Satisfies F (decode D) := by
  constructor
  · intro hf
    have he := feasible_canonical F D hf
    refine ⟨he, ?_⟩
    apply (assignment_feasible_iff F (decode D)).mp
    simpa [← he] using hf
  · rintro ⟨he,hs⟩
    rw [he]
    exact (assignment_feasible_iff F (decode D)).mpr hs

theorem reduction_correct (F : Formula n) :
    (∃ σ, Satisfies F σ) ↔ ∃ D, Feasible F D := by
  constructor
  · rintro ⟨σ,hs⟩
    exact ⟨deletions σ,(assignment_feasible_iff F σ).mpr hs⟩
  · rintro ⟨D,hD⟩
    exact ⟨decode D,(feasible_iff F D).mp hD |>.2⟩

theorem exact_bijection (F : Formula n) :
    Nonempty ({σ : Fin n → Bool // Satisfies F σ} ≃
      {D : Finset (Taxon n) // Feasible F D}) := by
  refine ⟨{
    toFun := fun σ => ⟨deletions σ.1, (assignment_feasible_iff F σ.1).mpr σ.2⟩
    invFun := fun D => ⟨decode D.1, ((feasible_iff F D.1).mp D.2).2⟩
    left_inv := ?_
    right_inv := ?_ }⟩
  · intro σ
    apply Subtype.ext
    exact decode_deletions σ.1
  · intro D
    apply Subtype.ext
    exact (feasible_canonical F D.1 D.2).symm

theorem exact_repair_count (F : Formula n) :
    Nat.card {σ : Fin n → Bool // Satisfies F σ} =
      Nat.card {D : Finset (Taxon n) // Feasible F D} := by
  exact Nat.card_congr (Classical.choice (exact_bijection F))

theorem parameter_bound (F : Formula n) (D : Finset (Taxon n))
    (hf : Feasible F D) : D.card = n ∧ Fintype.card (Taxon n) = 3*n+6 := by
  constructor
  · rw [feasible_canonical F D hf, card_deletions]
  · exact taxon_count

/-- Explicitly removes the empty markers and suppresses unary gene/species nodes. -/
theorem ordinary_tree_reduction (F : Formula n) :
    (∃ σ, Satisfies F σ) ↔
      ∃ D : Finset (Taxon n), D.card ≤ n ∧
        MD (tidy (species n)) (tidy (keep (gene F) (survivors D))) := by
  simp only [md_tidy_iff]
  exact reduction_correct F

/-- Logical transfer to any compression target language. Polynomial running time
and length bounds are accounted for separately in the manuscript. -/
theorem compression_correctness {β : Type*} (F : Formula n)
    (compress : Formula n → β) (accept : β → Prop)
    (hc : ∀ E, accept (compress E) ↔ ∃ D, Feasible E D) :
    accept (compress F) ↔ ∃ σ, Satisfies F σ := by
  rw [hc, ← reduction_correct]

end SpeciesRemovalKernel

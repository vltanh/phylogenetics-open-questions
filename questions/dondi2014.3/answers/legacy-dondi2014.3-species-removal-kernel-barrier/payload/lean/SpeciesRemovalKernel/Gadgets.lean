import SpeciesRemovalKernel.Taxa

namespace SpeciesRemovalKernel
open Tree
variable {n : ℕ}

/-- The variable gadget forces a deletion even if unrelated taxa are deleted. -/
theorem variable_forces (i : Fin n) (D : Finset (Taxon n)) (hd : D.card ≤ n)
    (hm : MD (species n) (keep (variableBlock i) (survivors D))) :
    pos i ∈ D ∨ neg i ∈ D := by
  by_contra hboth
  push_neg at hboth
  have hp : pos i ∈ survivors D := by simp [survivors, hboth.1]
  have hn : neg i ∈ survivors D := by simp [survivors, hboth.2]
  have hg := hm.2.2
  have ha : support (keep (fork (tip (pos i)) (tip (neg i))) (survivors D)) =
      {pos i, neg i} := by simp [keep, support, hp, hn]
  have hz : support (keep (bundle (Z n)) (survivors D)) = Z n ∩ survivors D := by
    simp [support_keep, support_bundle]
  change Good (species n)
    (support (keep (fork (tip (pos i)) (tip (neg i))) (survivors D)))
    (support (keep (bundle (Z n)) (survivors D))) at hg
  rw [ha, hz] at hg
  have hw := guards_survive D hd
  have hs : ¬ Sep (species n) {pos i, neg i} (Z n ∩ survivors D) := by
    apply no_sep_species
    · intro hh
      have hh' := hh (by simp : neg i ∈ ({pos i, neg i} : Finset (Taxon n)))
      exact neg_not_left i hh'
    · intro hh
      have hh' := hh (by simp : pos i ∈ ({pos i, neg i} : Finset (Taxon n)))
      exact pos_not_right i hh'
    · intro hh
      have hh' := hh (by simp : pos i ∈ ({pos i, neg i} : Finset (Taxon n)))
      simpa [pos, h] using hh'
    · intro hh
      rcases hw with ⟨x,hx⟩
      have hx' : x = h := by simpa using hh hx
      subst x
      exact anchor_not_Z (Finset.mem_inter.mp hx).1
  rcases hg with he | he | hi | he
  · have hh : pos i ∈ (∅ : Finset (Taxon n)) := by rw [← he]; simp
    simpa using hh
  · exact hw.ne_empty he
  · rcases hi with ⟨x,hx⟩
    rcases Finset.mem_inter.mp hx with ⟨hpair,hz⟩
    have hxz := (Finset.mem_inter.mp hz).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpair
    rcases hpair with rfl | rfl
    · exact pos_not_Z i hxz
    · exact neg_not_Z i hxz
  · exact hs he

theorem variable_assignment (i : Fin n) (σ : Fin n → Bool) :
    MD (species n) (keep (variableBlock i) (survivors (deletions σ))) := by
  let K := survivors (deletions σ)
  have hz : MD (species n) (keep (bundle (Z n)) K) :=
    md_keep_subtree _ _ z_subtree
  cases hi : σ i with
  | false =>
      have hp : pos i ∉ K := by simp [K, survivors, hi]
      have hn : neg i ∈ K := by simp [K, survivors, hi]
      change MD (species n) (keep (variableBlock i) K)
      simp only [variableBlock, keep, if_neg hp, if_pos hn]
      refine ⟨⟨trivial, trivial, Or.inl rfl⟩, hz, ?_⟩
      apply Or.inr; apply Or.inr; apply Or.inr
      simpa [support, support_keep, support_bundle] using
        sep_neg_guards i (Finset.inter_subset_left : Z n ∩ K ⊆ Z n)
  | true =>
      have hp : pos i ∈ K := by simp [K, survivors, hi]
      have hn : neg i ∉ K := by simp [K, survivors, hi]
      change MD (species n) (keep (variableBlock i) K)
      simp only [variableBlock, keep, if_pos hp, if_neg hn]
      refine ⟨⟨trivial, trivial, Or.inr (Or.inl rfl)⟩, hz, ?_⟩
      apply Or.inr; apply Or.inr; apply Or.inr
      simpa [support, support_keep, support_bundle] using
        sep_pos_guards i (Finset.inter_subset_left : Z n ∩ K ⊆ Z n)

theorem clause_half_support (C : Finset (Literal n)) (E K : Finset (Taxon n))
    (he : E ⊆ support (baseSpecies n)) (hk : E ⊆ K) :
    support (keep (keep (baseSpecies n) (clauseTaxa C ∪ E)) K) =
      (clauseTaxa C ∩ K) ∪ E := by
  rw [support_keep, support_keep,
    Finset.inter_eq_right.mpr (Finset.union_subset (clause_subset_base C) he)]
  ext x
  simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨hc | he', hx⟩
    · exact Or.inl ⟨hc,hx⟩
    · exact Or.inr he'
  · rintro (⟨hc,hx⟩ | he')
    · exact ⟨Or.inl hc,hx⟩
    · exact ⟨Or.inr he',hk he'⟩

theorem clause_intersection (C : Finset (Literal n)) (K : Finset (Taxon n)) :
    ((clauseTaxa C ∩ K) ∪ {a,b}) ∩ ((clauseTaxa C ∩ K) ∪ {c,d}) =
      clauseTaxa C ∩ K := by
  ext x
  by_cases hx : x ∈ clauseTaxa C ∩ K
  · simp [hx]
  · rcases x with (literal | (guardIndex | anchor))
    · simp [hx, a, b, c, d]
    · simp [hx, a, b, c, d]
    · fin_cases anchor <;> simp [hx, a, b, c, d]

/-- Clause roots are apparent duplications exactly when a literal survives. -/
theorem clause_test (C : Finset (Literal n)) (K : Finset (Taxon n))
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hd : d ∈ K) :
    MD (species n) (keep (clauseBlock C) K) ↔ (clauseTaxa C ∩ K).Nonempty := by
  have ml : MD (species n) (keep (keep (baseSpecies n) (clauseTaxa C ∪ {a,b})) K) := by
    rw [keep_keep]
    exact md_keep_subtree _ _ base_subtree
  have mr : MD (species n) (keep (keep (baseSpecies n) (clauseTaxa C ∪ {c,d})) K) := by
    rw [keep_keep]
    exact md_keep_subtree _ _ base_subtree
  have sl := clause_half_support C ({a,b} : Finset (Taxon n)) K
    (Finset.insert_subset_iff.mpr ⟨by simp [a, h],
      Finset.singleton_subset_iff.mpr (by simp [b, h])⟩)
    (Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩)
  have sr := clause_half_support C ({c,d} : Finset (Taxon n)) K
    (Finset.insert_subset_iff.mpr ⟨by simp [c, h],
      Finset.singleton_subset_iff.mpr (by simp [d, h])⟩)
    (Finset.insert_subset_iff.mpr ⟨hc, Finset.singleton_subset_iff.mpr hd⟩)
  let X := clauseTaxa C ∩ K
  have hla : a ∈ X ∪ {a,b} := by simp
  have hlb : b ∈ X ∪ {a,b} := by simp
  have hrc : c ∈ X ∪ {c,d} := by simp
  have hnsep : ¬ Sep (species n) (X ∪ {a,b}) (X ∪ {c,d}) := by
    apply no_sep_species
    · intro hh; exact b_not_left (hh hlb)
    · intro hh; exact a_not_right (hh hla)
    · intro hh; have := hh hla; simpa [a,h] using this
    · intro hh; have := hh hrc; simpa [c,h] using this
  have hle : X ∪ {a,b} ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨a,hla⟩
  have hre : X ∪ {c,d} ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨c,hrc⟩
  change (MD (species n) (keep (keep (baseSpecies n) (clauseTaxa C ∪ {a,b})) K) ∧
    MD (species n) (keep (keep (baseSpecies n) (clauseTaxa C ∪ {c,d})) K) ∧ Good (species n)
    (support (keep (keep (baseSpecies n) (clauseTaxa C ∪ {a,b})) K))
    (support (keep (keep (baseSpecies n) (clauseTaxa C ∪ {c,d})) K))) ↔ _
  rw [sl,sr]
  change (MD (species n) (keep (keep (baseSpecies n) (clauseTaxa C ∪ {a,b})) K) ∧
    MD (species n) (keep (keep (baseSpecies n) (clauseTaxa C ∪ {c,d})) K) ∧
    Good (species n) (X ∪ {a,b}) (X ∪ {c,d})) ↔ X.Nonempty
  have hinter : (X ∪ {a,b}) ∩ (X ∪ {c,d}) = X := clause_intersection C K
  simp only [Good, ml, mr, true_and, hle, hre, hnsep, false_or, or_false, hinter]

theorem block_support_base (F : Formula n) {t : Tree (Taxon n)} (ht : t ∈ blocks F) :
    support t ⊆ support (baseSpecies n) := by
  simp only [blocks, List.mem_cons, List.mem_append, List.mem_ofFn, List.mem_map] at ht
  rcases ht with rfl | (⟨i,rfl⟩ | ⟨C,hC,rfl⟩)
  · exact Finset.Subset.refl _
  · intro x hx
    simp only [variableBlock, support, support_bundle, Finset.mem_union,
      Finset.mem_singleton] at hx
    rcases hx with (rfl | rfl) | hx
    · simp [pos,h]
    · simp [neg,h]
    · rcases Finset.mem_image.mp hx with ⟨i,_,rfl⟩
      simp [guard,h]
  · intro x hx
    simp only [clauseBlock, support, support_keep, Finset.mem_union,
      Finset.mem_inter] at hx
    rcases hx with hx | hx <;> exact hx.1

theorem wrap_kept {t : Tree (Taxon n)} {K : Finset (Taxon n)}
    (ht : support t ⊆ support (baseSpecies n)) (hh : h ∈ K)
    (hm : MD (species n) (keep t K)) : MD (species n) (keep (wrap t) K) := by
  simp only [wrap, keep, if_pos hh]
  refine ⟨trivial,hm,Or.inr (Or.inr (Or.inr ?_))⟩
  exact Or.inl ⟨Finset.Subset.refl _, by
    rw [support_keep]
    exact Finset.inter_subset_left.trans ht⟩

theorem wrap_shared {t : Tree (Taxon n)} {K : Finset (Taxon n)} (hh : h ∈ K) :
    h ∈ support (keep (wrap t) K) := by
  simp [wrap, support_keep, support, hh]

theorem block_in_gene (F : Formula n) {t : Tree (Taxon n)} (ht : t ∈ blocks F) :
    Subtree t (gene F) := by
  exact subtree_trans (Subtree.right (Subtree.here t))
    (member_subtree_combine (List.mem_map.mpr ⟨t,ht,rfl⟩))

end SpeciesRemovalKernel

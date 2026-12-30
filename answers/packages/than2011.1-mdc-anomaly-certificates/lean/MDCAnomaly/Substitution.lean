module

public import MDCAnomaly.Clades

@[expose] public section
namespace MDCAnomaly
open MDCAnomaly.Tree

theorem substitution_membership (i : ℕ) (K g : Tree) :
    i ∈ taxa (substBlock K g) ↔
      (i ≠ 0 ∧ i ∈ taxa g) ∨ (0 ∈ taxa g ∧ i ∈ taxa K) := by
  induction g with
  | leaf j =>
    by_cases h : j = 0
    · simp [substBlock, h, taxa]
    · simp [substBlock, h, taxa, Ne.symm h]
      intro e; exact e ▸ h
  | fork a b ih jh =>
    simp only [substBlock, taxa, Finset.mem_union, ih, jh]
    grind

private theorem core_mem {i : ℕ} {g : Tree} (h : taxa g ⊆ taxa reference)
    (he : i ≠ 0) (hi : i ∈ taxa g) : i ∈ taxa core := by
  have h0 := h hi
  change i ∈ taxa core ∪ ({0} : Cluster) at h0
  exact (Finset.mem_union.mp h0).resolve_right (by simpa using he)

private theorem exclude {i : ℕ} {g K : Tree} (hk : block K) (h : taxa g ⊆ taxa reference)
    (hi : i ∈ taxa K) : ¬ (i ≠ 0 ∧ i ∈ taxa g) := by
  rintro ⟨he, e⟩
  exact Finset.disjoint_left.mp hk.2 hi (core_mem h he e)

theorem substitution_valid (K g : Tree) (hk : block K) (hg : valid g)
    (h : taxa g ⊆ taxa reference) : valid (substBlock K g) := by
  induction g with
  | leaf i => by_cases he : i = 0 <;> simp [substBlock, he, hk.1, valid]
  | fork a b ih jh =>
    rw [taxa] at h
    have ha := Finset.Subset.trans Finset.subset_union_left h
    have hb := Finset.Subset.trans Finset.subset_union_right h
    refine ⟨ih hg.1 ha, jh hg.2.1 hb, Finset.disjoint_left.mpr ?_⟩
    intro i hi hj
    rw [substitution_membership] at hi hj
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact Finset.disjoint_left.mp hg.2.2 hi.2 hj.2
    · exact exclude hk ha hj.2 hi
    · exact exclude hk hb hi.2 hj
    · exact Finset.disjoint_left.mp hg.2.2 hi.1 hj.1

theorem substitution_subset (K a b : Tree) (hk : block K)
    (ha : taxa a ⊆ taxa reference) (hb : taxa b ⊆ taxa reference) :
    taxa (substBlock K a) ⊆ taxa (substBlock K b) ↔ taxa a ⊆ taxa b := by
  constructor
  · intro h i hi
    by_cases he : i = 0
    · subst i
      obtain ⟨j, hj⟩ := taxa_nonempty K
      have e := (substitution_membership _ _ _).mp
        (h ((substitution_membership j K a).mpr (Or.inr ⟨hi, hj⟩)))
      exact (e.resolve_left (exclude hk hb hj)).1
    · have e := (substitution_membership _ _ _).mp
        (h ((substitution_membership i K a).mpr (Or.inl ⟨he, hi⟩)))
      exact (e.resolve_right (fun t => exclude hk ha t.2 ⟨he,hi⟩)).2
  · intro h i hi
    rw [substitution_membership] at hi ⊢
    exact hi.imp (fun e => ⟨e.1, h e.2⟩) (fun e => ⟨h e.1, e.2⟩)

theorem block_occurs (K g : Tree) (h : 0 ∈ taxa g) : part K (substBlock K g) := by
  induction g with
  | leaf i =>
    have e : 0 = i := by simpa [taxa] using h
    simpa [e.symm, substBlock] using self_part K
  | fork a b ih jh =>
    exact Or.inr ((Finset.mem_union.mp h).imp ih jh)

theorem substitution_pieces (K g t : Tree) (hk : block K)
    (hg : taxa g ⊆ taxa reference) (ht : taxa t ⊆ taxa reference) :
    purePieces (substBlock K g) (mask (substBlock K t)) = purePieces g (mask t) := by
  induction g with
  | leaf i =>
    by_cases h : taxa (leaf i) ⊆ taxa t
    · rw [pieces_full _ _ ((substitution_subset _ _ _ hk hg ht).mpr h), pieces_full _ _ h]
    rw [purePieces.eq_def (leaf i), ite_eq_right (mt (fits _ _).mp h)]
    apply pieces_disjoint
    apply Finset.disjoint_left.mpr
    intro j hj hj'
    have he : i ∉ taxa t := fun hi => h (Finset.singleton_subset_iff.mpr hi)
    rw [substitution_membership] at hj hj'
    rcases hj with ⟨hn, hi⟩ | ⟨hi,hk'⟩
    · have e : j = i := by simpa [taxa] using hi
      exact he (e ▸ (hj'.resolve_right (fun a => exclude hk hg a.2 ⟨hn, hi⟩)).2)
    · have e : 0 = i := by simpa [taxa] using hi
      exact he (e ▸ (hj'.resolve_left (exclude hk ht hk')).1)
  | fork a b ih jh =>
    by_cases h : taxa (fork a b) ⊆ taxa t
    · rw [pieces_full _ _ ((substitution_subset _ _ _ hk hg ht).mpr h), pieces_full _ _ h]
    have e := mt (substitution_subset _ _ _ hk hg ht).mp h
    rw [substBlock, pieces_split _ _ _ e, pieces_split _ _ _ h]
    rw [ih (Finset.Subset.trans Finset.subset_union_left hg),
      jh (Finset.Subset.trans Finset.subset_union_right hg)]

theorem substitution_cost (K g t : Tree) (hk : block K) (hg : good g)
    (ht : taxa t ⊆ taxa reference) :
    dcCost (substBlock K g) (substBlock K t) = dcCost g t := by
  have hs := hg.2.subset
  induction t with
  | leaf i =>
    by_cases h : i = 0
    · subst i
      have e := block_occurs K g (by rw [hg.2]; simp [reference, taxa])
      exact part_cost _ _ e (substitution_valid _ _ hk hg.1 hs)
    · simp [substBlock, h, dcCost, internalMasks]
  | fork a b ih jh =>
    have hp := substitution_pieces _ _ _ hk hs ht
    rw [substBlock] at hp
    rw [substBlock, dc_fork, dc_fork g, hp]
    rw [ih (Finset.Subset.trans Finset.subset_union_left ht),
      jh (Finset.Subset.trans Finset.subset_union_right ht)]

end MDCAnomaly

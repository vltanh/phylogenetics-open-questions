module
public import GuideDegradation.Defs

@[expose] public section
namespace GuideDegradation
open Finset

variable {α : Type*} [DecidableEq α]
variable {U : Finset α} {a : α} {E : Finset (Finset α)} {e f c d : Finset α}

theorem ancestors_subset (E : Finset (Finset α)) (e : Finset α) :
    ancestors E e ⊆ E := filter_subset _ _

@[simp] theorem not_mem_ancestors_self (E : Finset (Finset α)) (e : Finset α) :
    e ∉ ancestors E e := by simp [ancestors]

theorem positive_subset (E : Finset (Finset α)) (e : Finset α) :
    positive E e ⊆ E := sdiff_subset

theorem negative_subset (he : e ∈ E) : negative E e ⊆ E := by
  intro c hc
  rcases mem_insert.mp hc with rfl | hc
  · exact he
  · exact ancestors_subset E e hc

theorem complement_injective (hc : c ⊆ U) (hd : d ⊆ U)
    (h : U \ c = U \ d) : c = d := by
  ext x
  have hx : x ∈ U \ c ↔ x ∈ U \ d := by rw [h]
  by_cases hu : x ∈ U
  · simpa only [mem_sdiff, hu, true_and, not_iff_not] using hx
  · constructor
    · intro hxc; exact False.elim (hu (hc hxc))
    · intro hxd; exact False.elim (hu (hd hxd))

theorem complement_card (hG : GoodEdges U a E) (Q : Finset (Finset α))
    (hQ : Q ⊆ E) : (Q.image (fun c => U \ c)).card = Q.card := by
  apply card_image_iff.mpr
  intro c hc d hd h
  exact complement_injective (hG.2 c (hQ hc)).2.1 (hG.2 d (hQ hd)).2.1 h

omit [DecidableEq α] in
theorem absent_anchor (hG : GoodEdges U a E) (hc : c ∈ E) : a ∉ c :=
  (hG.2 c hc).2.2

theorem present_anchor_complement (hG : GoodEdges U a E) (hc : c ∈ E) :
    a ∈ U \ c := mem_sdiff.mpr ⟨hG.1, absent_anchor hG hc⟩

theorem positive_negative_disjoint (hG : GoodEdges U a E)
    (P Q : Finset (Finset α)) (hP : P ⊆ E) (hQ : Q ⊆ E) :
    Disjoint P (Q.image (fun c => U \ c)) := by
  apply disjoint_left.mpr
  intro c hc hc'
  obtain ⟨d, hd, rfl⟩ := mem_image.mp hc'
  exact absent_anchor hG (hP hc) (present_anchor_complement hG (hQ hd))

/-- Every local global-split side is nonempty and proper. -/
theorem rootSides_proper (hG : GoodEdges U a E) (he : e ∈ E)
    (hc : c ∈ rootSides U E e) : c.Nonempty ∧ c ⊂ U := by
  rcases mem_union.mp hc with hp | hn
  · have hg := hG.2 c (positive_subset E e hp)
    refine ⟨hg.1, (ssubset_iff_subset_ne).mpr ⟨hg.2.1, ?_⟩⟩
    intro h; subst c; exact hg.2.2 hG.1
  · obtain ⟨d, hd, rfl⟩ := mem_image.mp hn
    have hg := hG.2 d (negative_subset he hd)
    refine ⟨⟨a, present_anchor_complement hG (negative_subset he hd)⟩,
      (ssubset_iff_subset_ne).mpr ⟨sdiff_subset, ?_⟩⟩
    intro h
    obtain ⟨x, hx⟩ := hg.1
    have : x ∈ U \ d := h.symm ▸ hg.2.1 hx
    exact (mem_sdiff.mp this).2 hx

/-- `rootSides` has one more side than the original edge collection. -/
theorem rootSides_card (hG : GoodEdges U a E) (he : e ∈ E) :
    (rootSides U E e).card = E.card + 1 := by
  have hd := positive_negative_disjoint hG (positive E e) (negative E e)
    (positive_subset E e) (negative_subset he)
  rw [rootSides, card_union_of_disjoint hd, complement_card hG _ (negative_subset he)]
  have hp := card_sdiff_add_card_eq_card (ancestors_subset E e)
  have hn : (negative E e).card = (ancestors E e).card + 1 := by
    simp [negative]
  change (E \ ancestors E e).card + (negative E e).card = _
  omega

/-- The complete difference of the literal oriented side families. -/
theorem rootSides_sdiff (hG : GoodEdges U a E) (he : e ∈ E) (hf : f ∈ E) :
    rootSides U E e \ rootSides U E f =
      (ancestors E f \ ancestors E e) ∪
      (negative E e \ negative E f).image (fun c => U \ c) := by
  ext c
  constructor
  · intro hc
    obtain ⟨hce, hcf⟩ := mem_sdiff.mp hc
    rcases mem_union.mp hce with hp | hn
    · have hpe := mem_sdiff.mp hp
      have haf : c ∈ ancestors E f := by
        by_contra h
        exact hcf (mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hpe.1, h⟩)))
      exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨haf, hpe.2⟩))
    · obtain ⟨d, hd, rfl⟩ := mem_image.mp hn
      have hdf : d ∉ negative E f := by
        intro h
        exact hcf (mem_union.mpr (Or.inr (mem_image.mpr ⟨d, h, rfl⟩)))
      exact mem_union.mpr (Or.inr (mem_image.mpr ⟨d, mem_sdiff.mpr ⟨hd, hdf⟩, rfl⟩))
  · intro hc
    rcases mem_union.mp hc with hp | hn
    · obtain ⟨haf, hae⟩ := mem_sdiff.mp hp
      have hcE := ancestors_subset E f haf
      refine mem_sdiff.mpr ⟨mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hcE, hae⟩)), ?_⟩
      intro h
      rcases mem_union.mp h with hpos | hneg
      · exact (mem_sdiff.mp hpos).2 haf
      · obtain ⟨d, hd, hdc⟩ := mem_image.mp hneg
        exact absent_anchor hG hcE (hdc ▸ present_anchor_complement hG (negative_subset hf hd))
    · obtain ⟨d, hd, rfl⟩ := mem_image.mp hn
      obtain ⟨hde, hdf⟩ := mem_sdiff.mp hd
      have hdE := negative_subset he hde
      refine mem_sdiff.mpr ⟨mem_union.mpr (Or.inr (mem_image.mpr ⟨d, hde, rfl⟩)), ?_⟩
      intro h
      rcases mem_union.mp h with hpos | hneg
      · exact absent_anchor hG (positive_subset E f hpos) (present_anchor_complement hG hdE)
      · obtain ⟨d', hd', heq⟩ := mem_image.mp hneg
        have hdd : d' = d := complement_injective
          (hG.2 d' (negative_subset hf hd')).2.1 (hG.2 d hdE).2.1 heq
        exact hdf (hdd ▸ hd')

/-- Exact attachment loss for an arbitrary edge hierarchy. No graph-distance
or RF identity is taken as a hypothesis. -/
theorem rooting_distance (hG : GoodEdges U a E) (he : e ∈ E) (hf : f ∈ E) :
    (rootSides U E e \ rootSides U E f).card = edgeLoss E e f := by
  rw [rootSides_sdiff hG he hf]
  have hP : ancestors E f \ ancestors E e ⊆ E :=
    fun _ h => ancestors_subset E f (mem_sdiff.mp h).1
  have hQ : negative E e \ negative E f ⊆ E :=
    fun _ h => negative_subset he (mem_sdiff.mp h).1
  rw [card_union_of_disjoint (positive_negative_disjoint hG _ _ hP hQ),
    complement_card hG _ hQ]
  rfl

theorem positive_mem_iff (hc : c ∈ E) : c ∈ positive E e ↔ ¬ e ⊂ c := by
  simp [positive, ancestors, hc]

theorem negative_mem_iff (_he : e ∈ E) (hc : c ∈ E) :
    c ∈ negative E e ↔ e ⊆ c := by
  simp only [negative, mem_insert, ancestors, mem_filter, hc, true_and,
    ssubset_iff_subset_ne]
  constructor
  · rintro (hce | ⟨h, _⟩)
    · subst c; exact Subset.refl _
    · exact h
  · intro h
    by_cases hce : c = e
    · exact Or.inl hce
    · exact Or.inr ⟨h, Ne.symm hce⟩

/-- A side omitting the anchor can only come from the positive half. -/
theorem canonical_mem_rootSides (hG : GoodEdges U a E) (he : e ∈ E) (hc : c ∈ E) :
    c ∈ rootSides U E e ↔ c ∈ positive E e := by
  constructor
  · intro h
    rcases mem_union.mp h with hp | hn
    · exact hp
    · obtain ⟨d, hd, hdc⟩ := mem_image.mp hn
      exact False.elim (absent_anchor hG hc
        (hdc ▸ present_anchor_complement hG (negative_subset he hd)))
  · exact fun h => mem_union.mpr (Or.inl h)

theorem complement_mem_rootSides (hG : GoodEdges U a E) (he : e ∈ E) (hc : c ∈ E) :
    U \ c ∈ rootSides U E e ↔ c ∈ negative E e := by
  constructor
  · intro h
    rcases mem_union.mp h with hp | hn
    · exact False.elim (absent_anchor hG (positive_subset E e hp)
        (present_anchor_complement hG hc))
    · obtain ⟨d, hd, hdc⟩ := mem_image.mp hn
      have : d = c := complement_injective (hG.2 d (negative_subset he hd)).2.1
        (hG.2 c hc).2.1 hdc
      exact this ▸ hd
  · intro h; exact mem_union.mpr (Or.inr (mem_image.mpr ⟨c, h, rfl⟩))

/-- Distinct attachment edges yield distinct literal global split sides. -/
theorem rootSides_injective (hG : GoodEdges U a E) (he : e ∈ E) (hf : f ∈ E)
    (h : rootSides U E e = rootSides U E f) : e = f := by
  have ep : e ∈ positive E e := by simp [positive, he]
  have en : e ∈ negative E e := by simp [negative]
  have epf : e ∈ positive E f := (canonical_mem_rootSides hG hf he).mp
    (h ▸ (canonical_mem_rootSides hG he he).mpr ep)
  have enf : e ∈ negative E f := (complement_mem_rootSides hG hf he).mp
    (h ▸ (complement_mem_rootSides hG he he).mpr en)
  have hsub : f ⊆ e := (negative_mem_iff hf he).mp enf
  have hn : ¬ f ⊂ e := (positive_mem_iff he).mp epf
  by_contra hne
  exact hn ((ssubset_iff_subset_ne).mpr ⟨hsub, Ne.symm hne⟩)

/-- Common trivial leaf splits are retained at every attachment. -/
theorem localTrivial_subset (hH : Hierarchy U a E) (he : e ∈ E) :
    localTrivial U ⊆ rootSides U E e := by
  intro c hc
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
  by_cases hxa : x = a
  · subst x
    have htop : U.erase a ∈ E := hH.2.1
    have hesub : e ⊆ U.erase a := by
      intro y hy
      exact mem_erase.mpr ⟨fun h => (hH.1.2 e he).2.2 (h ▸ hy),
        (hH.1.2 e he).2.1 hy⟩
    have hn : U.erase a ∈ negative E e := (negative_mem_iff he htop).mpr hesub
    have hc : U \ U.erase a = {a} := by ext y; simp; aesop
    exact hc ▸ mem_union.mpr (Or.inr (mem_image.mpr ⟨U.erase a, hn, rfl⟩))
  · have hs := hH.2.2.1 x hx hxa
    apply (canonical_mem_rootSides hH.1 he hs).mpr
    apply (positive_mem_iff hs).mpr
    intro h
    have hecard := card_lt_card h
    have hnonempty := card_pos.mpr (hH.1.2 e he).1
    simp only [card_singleton] at hecard
    omega

theorem ancestors_antitone (h : e ⊆ f) : ancestors E f ⊆ ancestors E e := by
  intro c hc
  obtain ⟨hcE, hfc⟩ := mem_filter.mp hc
  exact mem_filter.mpr ⟨hcE, lt_of_le_of_lt h hfc⟩

theorem negative_antitone (he : e ∈ E) (hf : f ∈ E) (h : e ⊆ f) :
    negative E f ⊆ negative E e := by
  intro c hc
  have hcE := negative_subset hf hc
  exact (negative_mem_iff he hcE).mpr (h.trans ((negative_mem_iff hf hcE).mp hc))

theorem negative_inter_card (he : e ∈ E) (hf : f ∈ E) :
    (negative E e ∩ negative E f).card =
      (ancestors E e ∩ ancestors E f).card + (if e ⊆ f ∨ f ⊆ e then 1 else 0) := by
  by_cases hef : e ⊆ f
  · rw [inter_eq_right.mpr (negative_antitone he hf hef),
      inter_eq_right.mpr (ancestors_antitone hef), ite_eq_left (Or.inl hef)]
    simp [negative]
  · by_cases hfe : f ⊆ e
    · rw [inter_eq_left.mpr (negative_antitone hf he hfe),
        inter_eq_left.mpr (ancestors_antitone hfe), ite_eq_left (Or.inr hfe)]
      simp [negative]
    · have hset : negative E e ∩ negative E f = ancestors E e ∩ ancestors E f := by
        ext c
        constructor
        · intro h
          obtain ⟨hce, hcf⟩ := mem_inter.mp h
          have hcE := negative_subset he hce
          have hec := (negative_mem_iff he hcE).mp hce
          have hfc := (negative_mem_iff hf hcE).mp hcf
          have hce' : c ≠ e := fun h => hfe (h ▸ hfc)
          have hcf' : c ≠ f := fun h => hef (h ▸ hec)
          exact mem_inter.mpr
            ⟨mem_filter.mpr ⟨hcE, (ssubset_iff_subset_ne).mpr ⟨hec, Ne.symm hce'⟩⟩,
             mem_filter.mpr ⟨hcE, (ssubset_iff_subset_ne).mpr ⟨hfc, Ne.symm hcf'⟩⟩⟩
        · intro h
          exact mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp h).1,
            mem_insert_of_mem (mem_inter.mp h).2⟩
      rw [hset, ite_eq_right (by aesop), Nat.add_zero]

/-- A closed ancestor formula for the ordinary edge-path distance. The path
interpretation uses only the standard laminar-hierarchy representation of a
tree; this theorem proves the formula in the actual finite split coordinates. -/
theorem edgeLoss_formula (he : e ∈ E) (hf : f ∈ E) :
    edgeLoss E e f =
      (ancestors E e \ ancestors E f).card +
      (ancestors E f \ ancestors E e).card +
      (if e ⊆ f ∨ f ⊆ e then 0 else 1) := by
  have hn := card_sdiff_add_card_inter (negative E e) (negative E f)
  have ha := card_sdiff_add_card_inter (ancestors E e) (ancestors E f)
  have hi := negative_inter_card he hf
  have hc : (negative E e).card = (ancestors E e).card + 1 := by simp [negative]
  unfold edgeLoss
  by_cases h : e ⊆ f ∨ f ⊆ e
  · simp only [ite_eq_left h] at hi ⊢
    omega
  · simp only [ite_eq_right h] at hi ⊢
    omega

theorem edgeLoss_symmetric (he : e ∈ E) (hf : f ∈ E) :
    edgeLoss E e f = edgeLoss E f e := by
  rw [edgeLoss_formula he hf, edgeLoss_formula hf he]
  simp only [or_comm]
  omega

@[simp] theorem edgeLoss_self (E : Finset (Finset α)) (e : Finset α) :
    edgeLoss E e e = 0 := by simp [edgeLoss]

end GuideDegradation

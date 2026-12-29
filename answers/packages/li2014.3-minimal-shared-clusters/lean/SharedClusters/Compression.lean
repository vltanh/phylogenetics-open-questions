module

public import SharedClusters.Enclosures

@[expose] public section
namespace SharedClusters

noncomputable section

open Finset

open Relation
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]
    {F : Finset (Finset (Finset X))} {T V : PhyloTree X} {C A D U : Finset X}

theorem base_exists (T : PhyloTree X) (ha : A.Nonempty) : ∃ U, Base T A U := by
  let K := T.clades.filter (fun C => A ⊆ C)
  have h : univ ∈ K := mem_filter.mpr ⟨T.root_mem,subset_univ _⟩
  obtain ⟨U,hu,hm⟩ := K.exists_min_image card ⟨_,h⟩
  obtain ⟨hU,hA⟩ := mem_filter.mp hu
  refine ⟨U,hU,hA,fun D hd hs => ?_⟩
  rcases T.laminar U hU D hd with h|h|h
  · exact h
  · exact (eq_of_subset_of_card_le h (hm D (mem_filter.mpr ⟨hd,hs⟩))).ge
  · obtain ⟨x,hx⟩ := ha
    exact False.elim (disjoint_left.mp h (hA hx) (hs hx))

theorem base_unique (hu : Base T A U) (hd : Base T A D) : U = D := by
  exact subset_antisymm (hu.2.2 _ hd.1 hd.2.1) (hd.2.2 _ hu.1 hu.2.1)

theorem arc_forces (h : Arc F C D) : forces (F.biUnion id) C D := by
  obtain ⟨T,V,ht,hv,hC,h⟩ := h
  refine ⟨mem_biUnion.mpr ⟨_,ht,hC⟩,?_⟩
  rcases h with h|⟨hd,h⟩|⟨U,A,hu,ha,hd,hs⟩
  · exact ⟨mem_biUnion.mpr ⟨_,ht,h.1⟩,Or.inl h.2.1.1⟩
  · exact ⟨mem_biUnion.mpr ⟨_,hv,hd⟩,Or.inl h.2.1⟩
  · refine ⟨mem_biUnion.mpr ⟨_,hv,hd.1⟩,?_⟩
    by_cases h' : D ⊆ C
    · exact Or.inl h'
    right
    rintro (h|h|h)
    · exact hd.2.1.2 (hu.2.2 _ hd.1 h)
    · exact h' h
    · obtain ⟨x,hx⟩ := T.nonempty _ ha.1
      exact disjoint_left.mp h (ha.2.1.1 hx) (hs hx)

theorem descend (ht : T.clades ∈ F) (hc : C ∈ T.clades) (hd : D ∈ T.clades)
    (hs : D ⊆ C) : ReflTransGen (Arc F) C D := by
  induction C using WellFounded.induction (measure (fun S : Finset X => S.card)).wf with
  | h C ih =>
    by_cases h : C ⊆ D
    · rw [subset_antisymm h hs]
    obtain ⟨A,ha,hsub⟩ := child_above T hd ⟨hs,h⟩
    exact ReflTransGen.head ⟨T,T,ht,ht,hc,Or.inl ha⟩ (ih A (card_lt_card ha.2.1) ha.1 hsub)

theorem descend_meeting (ht : T.clades ∈ F) (hv : V.clades ∈ F)
    (hc : C ∈ T.clades) (hu : Base V C U) (hd : Child V U D) {x : X}
    (hx : x ∈ C) (hx' : x ∈ D) : ReflTransGen (Arc F) C D := by
  induction C using WellFounded.induction (measure (fun S : Finset X => S.card)).wf with
  | h C ih =>
    have hn : ¬ C ⊆ D := fun h => hd.2.1.2 (hu.2.2 D hd.1 h)
    have hk : 2 ≤ C.card := by
      by_contra! hk
      apply hn
      intro y hy
      rw [card_le_one.mp (show C.card ≤ 1 by omega) y hy x hx]
      exact hx'
    obtain ⟨A,ha,hxa⟩ := leaf_in_child T hc hk hx
    by_cases hs : A ⊆ D
    · exact .single ⟨T,V,ht,hv,hc,Or.inr (Or.inr ⟨U,A,hu,ha,hd,hs⟩)⟩
    have hb : Base V A U := by
      refine ⟨hu.1,ha.2.1.1.trans hu.2.1,fun B hb hsub => ?_⟩
      by_contra h
      have hbd : D ⊂ B := by
        refine ⟨?_,fun h' => hs (hsub.trans h')⟩
        rcases V.laminar _ hd.1 _ hb with h'|h'|h'
        · exact h'
        · exact False.elim (hs (hsub.trans h'))
        · exact False.elim (disjoint_left.mp h' hx' (hsub hxa))
      apply hd.2.2 _ hb hbd
      refine ⟨?_,h⟩
      rcases V.laminar _ hb _ hu.1 with h'|h'|h'
      · exact h'
      · exact False.elim (h h')
      · exact False.elim (disjoint_left.mp h' (hsub hxa) (hu.2.1 hx))
    exact ReflTransGen.head ⟨T,T,ht,ht,hc,Or.inl ha⟩ (ih A (card_lt_card ha.2.1) ha.1 hb hxa)

theorem clade_occurrence (hf : Forest F) (hc : C ∈ F.biUnion id) :
    ∃ T : PhyloTree X, T.clades ∈ F ∧ C ∈ T.clades := by
  obtain ⟨H,hH,h⟩ := mem_biUnion.mp hc
  obtain ⟨T,rfl⟩ := hf H hH
  exact ⟨T,hH,h⟩

theorem force_path (hf : Forest F) (h : forces (F.biUnion id) C D) :
    ReflTransGen (Arc F) C D := by
  obtain ⟨T,ht,hc⟩ := clade_occurrence hf h.1
  obtain ⟨V,hv,hd⟩ := clade_occurrence hf h.2.1
  rcases h.2.2 with h|h
  · obtain ⟨B,hb⟩ := base_exists T (V.nonempty D hd)
    exact (descend ht hc hb.1 (hb.2.2 _ hc h)).tail ⟨T,V,ht,hv,hb.1,Or.inr (Or.inl ⟨hd,hb⟩)⟩
  obtain ⟨U,hu⟩ := base_exists V (T.nonempty C hc)
  have hmeet : ¬ Disjoint C D := fun hd => h (Or.inr (Or.inr hd))
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hmeet
  have hdu : D ⊂ U := by
    have hn : ¬ U ⊆ D := fun he => h (Or.inl (hu.2.1.trans he))
    rcases V.laminar _ hd _ hu.1 with h'|h'|h'
    · exact ⟨h',hn⟩
    · exact False.elim (hn h')
    · exact False.elim (disjoint_left.mp h' hx' (hu.2.1 hx))
  obtain ⟨E,he,hs⟩ := child_above V hd hdu
  exact (descend_meeting ht hv hc hu he hx (hs hx')).trans (descend hv he.1 hd hs)

theorem compact_reachability (hf : Forest F) :
    ReflTransGen (Arc F) C D ↔ accessible (F.biUnion id) C D := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ e ih => exact ih.tail (arc_forces e)
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ e ih => exact ih.trans (force_path hf e)

end

end SharedClusters

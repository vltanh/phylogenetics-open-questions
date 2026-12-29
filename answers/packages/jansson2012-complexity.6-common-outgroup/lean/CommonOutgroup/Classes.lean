module

public import CommonOutgroup.Ratio
public import CommonOutgroup.Weights

@[expose] public section
namespace CommonOutgroup

noncomputable section

open Finset

variable {V : Type*} {R : Finset (Triple V)}
    {S T : Finset (Taxon V)} {x y z : Taxon V} {H B : Hierarchy V}

theorem in_class (H : Hierarchy V) (hx : x ∈ S) : x ∈ relatives H S x := by
  exact mem_relatives.mpr ⟨hx,.inl rfl⟩

theorem class_subset (H : Hierarchy V) (S : Finset (Taxon V)) (x : Taxon V) :
    relatives H S x ⊆ S := by
  exact fun _ h => (mem_relatives.mp h).1

theorem class_symm (hx : x ∈ S) (hy : y ∈ relatives H S x) : x ∈ relatives H S y := by
  rcases (mem_relatives.mp hy).2 with e | ⟨U,hU,hx',hy',h⟩
  · exact mem_relatives.mpr ⟨hx,.inl e.symm⟩
  · exact mem_relatives.mpr ⟨hx,.inr ⟨U,hU,hy',hx',h⟩⟩

variable [Fintype V]

theorem class_nested (hh : IsTree H) (hy : y ∈ relatives H S x) :
    relatives H S y ⊆ relatives H S x := by
  intro z hz
  rcases (mem_relatives.mp hy).2 with e | ⟨U,hU,hx',hy',hu⟩
  · exact e.symm ▸ hz
  rcases (mem_relatives.mp hz).2 with e | ⟨W,hW,hy'',hz',hw⟩
  · exact e ▸ hy
  refine mem_relatives.mpr ⟨(mem_relatives.mp hz).1,.inr ?_⟩
  rcases laminar_overlap hh hU hW hy' hy'' with h | h
  · exact ⟨W,hW,h hx',hz',hw⟩
  · exact ⟨U,hU,hx',h hz',hu⟩

theorem class_equal (hh : IsTree H) (hx : x ∈ S) (hy : y ∈ relatives H S x) :
    relatives H S y = relatives H S x := by
  exact Subset.antisymm (class_nested hh hy) (class_nested hh (class_symm hx hy))

theorem class_refinement (hb : AhoTree R B) (hh : IsTree H) (hf : R ⊆ shown H)
    (hs : S ∈ B) (hx : x ∈ S) : relatives B S x ⊆ relatives H S x := by
  intro y hy
  have hy' := (mem_relatives.mp hy).1
  by_cases hne : x = y
  · exact mem_relatives.mpr ⟨hy',.inl hne⟩
  obtain ⟨U,hU,hxu,hyu,hns⟩ := (mem_relatives.mp hy).2.resolve_left hne
  have hsub : U ⊂ S :=
    ⟨(laminar_overlap hb.1 hU hs hxu hx).resolve_right hns,hns⟩
  exact mem_relatives.mpr ⟨hy',.inr (path_cluster hh hf
    ((hb.2 S hs x hx y hy' hne).mp ⟨U,hU,hsub,hxu,hyu⟩) hne)⟩

variable [DecidableEq V]

omit [Fintype V] in
theorem mem_assigned {t : Triple V} : t ∈ assigned H S x ↔
    t.1 = x ∧ (t.2.1 ≠ x ∧ t.2.1 ∈ relatives H S x) ∧
      t.2.2 ∈ S ∧ t.2.2 ∉ relatives H S x := by
  simp only [assigned,mem_product,mem_erase,mem_sdiff,mem_singleton]

omit [Fintype V] in
theorem mem_node {t : Triple V} : t ∈ atNode H S ↔
    t.1 ∈ S ∧ (t.2.1 ≠ t.1 ∧ t.2.1 ∈ relatives H S t.1) ∧
      t.2.2 ∈ S ∧ t.2.2 ∉ relatives H S t.1 := by
  simp [atNode, mem_assigned]

theorem node_sound (H : Hierarchy V) (S : Finset (Taxon V)) : atNode H S ⊆ shown H := by
  rintro ⟨x,y,z⟩ h
  obtain ⟨_,⟨hne,hy⟩,hz,hz'⟩ := mem_node.mp h
  obtain ⟨U,hU,hxu,hyu,hns⟩ := (mem_relatives.mp hy).2.resolve_left hne.symm
  exact mem_shown.mpr ⟨hne.symm,U,hU,hxu,hyu,
    fun hzu => hz' (mem_relatives.mpr ⟨hz,.inr ⟨U,hU,hxu,hzu,hns⟩⟩)⟩

theorem cover_shown (hb : IsTree B) : B.biUnion (atNode B) = shown B := by
  apply Subset.antisymm
  · intro t ht
    obtain ⟨S,_,h⟩ := mem_biUnion.mp ht
    exact node_sound _ _ h
  · rintro ⟨x,y,z⟩ ht
    obtain ⟨hne,U,hU,hxu,hyu,hzu⟩ := mem_shown.mp ht
    obtain ⟨S,hs,hx,hy,hz,hmin⟩ := minimal_cluster hb x y z
    refine mem_biUnion.mpr ⟨S,hs,mem_node.mpr ⟨hx,⟨hne.symm,mem_relatives.mpr
      ⟨hy,.inr ⟨U,hU,hxu,hyu,fun h => hzu (h hz)⟩⟩⟩,hz,?_⟩⟩
    intro h
    have hne' : x ≠ z := fun e => hzu (e ▸ hxu)
    obtain ⟨W,hW,hxw,hzw,hsw⟩ := (mem_relatives.mp h).2.resolve_left hne'
    have huw := (laminar_overlap hb hU hW hxu hxw).resolve_right (fun h => hzu (h hzw))
    exact hsw (hmin W hW hxw (huw hyu) hzw)

theorem node_disjoint (hb : IsTree B)
    (hsub : ∀ S ∈ B, ∀ x ∈ S, relatives B S x ⊆ relatives H S x) :
    (B : Set (Finset (Taxon V))).PairwiseDisjoint (atNode H) := by
  intro S hs T ht hne
  apply disjoint_left.mpr
  intro t hs' ht'
  obtain ⟨hx,_,hz,hz'⟩ := mem_node.mp hs'
  obtain ⟨hx',_,hw,hw'⟩ := mem_node.mp ht'
  rcases laminar_overlap hb hs ht hx hx' with h | h
  · exact hw' (hsub T ht t.1 hx' (mem_relatives.mpr ⟨hw,
      .inr ⟨S,hs,hx,hz,fun f => hne (Subset.antisymm h f)⟩⟩))
  · exact hz' (hsub S hs t.1 hx (mem_relatives.mpr ⟨hz,
      .inr ⟨T,ht,hx',hw,fun f => hne (Subset.antisymm f h)⟩⟩))

omit [Fintype V] in
theorem node_card (H : Hierarchy V) (S : Finset (Taxon V)) :
    (atNode H S).card = ∑ x ∈ S, localWeight S.card (relatives H S x).card := by
  have hd : (S : Set (Taxon V)).PairwiseDisjoint (assigned H S) := by
    intro x _ y _ hne
    exact disjoint_left.mpr fun _ h k =>
      hne ((mem_assigned.mp h).1.symm.trans (mem_assigned.mp k).1)
  rw [atNode,card_biUnion hd]
  apply sum_congr rfl
  intro x hx
  rw [assigned]
  dsimp only
  rw [card_product,card_product,card_singleton,one_mul,card_erase_of_mem (in_class H hx),
    card_sdiff_of_subset (class_subset H S x),localWeight]

end

end CommonOutgroup

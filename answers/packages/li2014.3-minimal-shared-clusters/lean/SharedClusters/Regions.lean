module

public import SharedClusters.Enclosures

@[expose] public section
namespace SharedClusters

noncomputable section

open Finset

open scoped Classical

variable {X : Type*} [DecidableEq X] {H : Finset (Finset X)} {C D U S Z : Finset X}
    {x y : X}

theorem mem_profile :
    C ∈ profile H U x ↔ C ∈ band H U ∧ x ∈ C := by
  exact mem_filter

theorem mem_region :
    y ∈ region H U x ↔ y ∈ U ∧ profile H U y = profile H U x := by
  exact mem_filter

theorem in_region (H : Finset (Finset X)) (hx : x ∈ U) : x ∈ region H U x := by
  exact mem_region.mpr ⟨hx,rfl⟩

theorem region_member (H : Finset (Finset X)) (hx : x ∈ U) :
    region H U x ∈ regions H U := by
  exact mem_image_of_mem _ hx

theorem region_subset (hz : Z ∈ regions H U) : Z ⊆ U := by
  obtain ⟨_,_,rfl⟩ := mem_image.mp hz
  exact filter_subset _ _

theorem region_nonempty (hz : Z ∈ regions H U) : Z.Nonempty := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact ⟨x,in_region H hx⟩

theorem region_unique (hz : Z ∈ regions H U) (hx : x ∈ Z) :
    Z = region H U x := by
  obtain ⟨y,_,rfl⟩ := mem_image.mp hz
  unfold region
  rw [(mem_region.mp hx).2]

theorem regions_cover (H : Finset (Finset X)) (U : Finset X) :
    blockUnion (regions H U) = U := by
  apply subset_antisymm
  · intro x hx
    obtain ⟨Z,hz,hx⟩ := mem_biUnion.mp hx
    exact region_subset hz hx
  · exact fun x hx => mem_biUnion.mpr ⟨_,region_member H hx,in_region H hx⟩

theorem region_band (hz : Z ∈ regions H U) (hc : C ∈ band H U) (hx : x ∈ Z)
    (hxc : x ∈ C) : Z ⊆ C := by
  rw [region_unique hz hx]
  intro y hy
  have h : C ∈ profile H U y := by
    rw [(mem_region.mp hy).2]
    exact mem_profile.mpr ⟨hc,hxc⟩
  exact (mem_profile.mp h).2

theorem soft_region (hs : Soft H S) (hu : S ⊂ U) (hx : x ∈ S) :
    S ⊆ region H U x := by
  have h (C : Finset X) (hc : C ∈ band H U) (a : X) (ha : a ∈ S) (hac : a ∈ C) :
      S ⊆ C := by
    obtain ⟨hC,he,_⟩ := mem_band.mp hc
    rcases hs C hC with h | h | h
    · exact h
    · exact False.elim (hu.2 (he ▸ enclosure_least hs h))
    · exact False.elim (disjoint_left.mp h ha hac)
  intro y hy
  refine mem_region.mpr ⟨hu.1 hy,?_⟩
  ext C
  simp only [mem_profile]
  exact ⟨fun ⟨hc,hyc⟩ => ⟨hc,h C hc y hy hyc hx⟩,
    fun ⟨hc,hxc⟩ => ⟨hc,h C hc x hx hxc hy⟩⟩

theorem different_regions (hc : C ∈ band H U) (hx : x ∈ C) (hy : y ∈ U) (hyn : y ∉ C) :
    region H U x ≠ region H U y := by
  intro he
  have hu := (mem_band.mp hc).2.2.1 hx
  have hm : y ∈ region H U x := by rw [he]; exact in_region H hy
  exact hyn (region_band (region_member H hu) hc (in_region H hu) hx hm)

theorem many_regions (hu : U ∈ branching H) : 3 ≤ (regions H U).card := by
  obtain ⟨C,hc⟩ := mem_branching.mp hu
  obtain ⟨hC,rfl,hc'⟩ := mem_band.mp hc
  have hn := (band_iff hC).mp hc
  unfold Soft at hn
  push Not at hn
  obtain ⟨D,hD,hn⟩ := hn
  have hd : D ∈ band H (enclosure H C) :=
    (band_component hc).mpr ⟨.single ⟨hC,hD,Or.inr hn⟩,
      .single ⟨hD,hC,Or.inr (fun h => hn (compatible_symm h))⟩⟩
  have hd' := (mem_band.mp hd).2.2
  have hmeet : (C ∩ D).Nonempty := by
    by_contra hh
    apply hn
    exact Or.inr (Or.inr (disjoint_left.mpr fun x hx hy => hh ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩))
  obtain ⟨x,hx⟩ := hmeet
  obtain ⟨hxc,hxd⟩ := mem_inter.mp hx
  obtain ⟨y,hy⟩ := nonempty_sdiff_of_not_subset (fun h => hn (Or.inl h))
  obtain ⟨hyc,hyd⟩ := mem_sdiff.mp hy
  obtain ⟨z,hz⟩ := nonempty_sdiff_of_not_subset (fun h => hn (Or.inr (Or.inl h)))
  obtain ⟨hzd,hzc⟩ := mem_sdiff.mp hz
  have hxy := different_regions hd hxd (hc'.1 hyc) hyd
  have hxz := different_regions hc hxc (hd'.1 hzd) hzc
  have hyz := different_regions hc hyc (hd'.1 hzd) hzc
  let R := region H (enclosure H C)
  have hsub : ({R x,R y,R z} : Finset _) ⊆ regions H (enclosure H C) := by
    simp [R,insert_subset_iff,region_member _ (hc'.1 hxc),region_member _ (hc'.1 hyc),
      region_member _ (hd'.1 hzd)]
  have hsize := card_le_card hsub
  simpa [R,hxy,hxz,hyz] using hsize

theorem uniform_region (hu : U ∉ branching H) :
    region H U x = U := by
  have h : band H U = ∅ := not_nonempty_iff_eq_empty.mp (fun hh => hu (mem_branching.mpr hh))
  ext y
  simp [mem_region,profile,h]

theorem region_proper (hu : U ∈ branching H) (hz : Z ∈ regions H U) : Z ⊂ U := by
  refine ⟨region_subset hz,fun h => ?_⟩
  have he : (regions H U).card ≤ 1 := by
    apply card_le_one.mpr
    have hh (D) (hd : D ∈ regions H U) : D = Z := by
      obtain ⟨y,hy⟩ := region_nonempty hd
      exact (region_unique hd hy).trans (region_unique hz (h (region_subset hd hy))).symm
    exact fun C hc D hd => (hh C hc).trans (hh D hd).symm
  have := many_regions hu
  omega

theorem region_soft (hu : Soft H U) (hz : Z ∈ regions H U) : Soft H Z := by
  intro C hC
  by_cases hd : Disjoint Z C
  · exact Or.inr (Or.inr hd)
  obtain ⟨x,hx,hxc⟩ := not_disjoint_iff.mp hd
  rcases hu C hC with h | h | h
  · exact Or.inl ((region_subset hz).trans h)
  · have hsub := enclosure_least hu h
    by_cases he : U ⊆ enclosure H C
    · by_cases h' : U ⊆ C
      · exact Or.inl ((region_subset hz).trans h')
      · exact Or.inl (region_band hz
          (mem_band.mpr ⟨hC,subset_antisymm hsub he,h,h'⟩) hx hxc)
    · right
      left
      rw [region_unique hz hx]
      exact (in_enclosure hC).trans
        (soft_region (enclosure_soft hC) ⟨hsub,he⟩ (in_enclosure hC hxc))
  · exact False.elim (disjoint_left.mp h (region_subset hz hx) hxc)

theorem region_strong (hu : Strong H U) (hz : Z ∈ regions H U) : Strong H Z := by
  refine ⟨region_soft hu.1 hz,fun S hs => ?_⟩
  by_cases hd : Disjoint Z S
  · exact Or.inr (Or.inr hd)
  obtain ⟨x,hx,hxs⟩ := not_disjoint_iff.mp hd
  by_cases h : U ⊆ S
  · exact Or.inl ((region_subset hz).trans h)
  rcases hu.2 S hs with h' | h' | h'
  · exact False.elim (h h')
  · rw [region_unique hz hx]
    exact Or.inr (Or.inl (soft_region hs ⟨h',h⟩ hxs))
  · exact False.elim (disjoint_left.mp h' (region_subset hz hx) hxs)

variable [Fintype X]

theorem group_soft (hu : U ∈ shells H) (hz : Z ∈ regions H U) (hs : S ⊆ Z)
    (hf : ∀ D ∈ shells H, D ⊂ U → ∀ a ∈ S, a ∈ D → D ⊆ S) :
    Soft H S := by
  intro C hC
  by_cases hd : Disjoint S C
  · exact Or.inr (Or.inr hd)
  obtain ⟨x,hx,hxc⟩ := not_disjoint_iff.mp hd
  have hu' := (shell_strong hu).1
  by_cases h : U ⊆ C
  · exact Or.inl (hs.trans ((region_subset hz).trans h))
  have h' : C ⊆ U := by
    rcases hu' C hC with h' | h' | h'
    · exact False.elim (h h')
    · exact h'
    · exact False.elim (disjoint_left.mp h' (region_subset hz (hs hx)) hxc)
  have he := enclosure_least hu' h'
  by_cases h₁ : U ⊆ enclosure H C
  · exact Or.inl (hs.trans (region_band hz
      (mem_band.mpr ⟨hC,subset_antisymm he h₁,h',h⟩) (hs hx) hxc))
  · exact Or.inr (Or.inl ((in_enclosure hC).trans
      (hf _ (enclosure_shell hC) ⟨he,h₁⟩ x hx (in_enclosure hC hxc))))

end

end SharedClusters

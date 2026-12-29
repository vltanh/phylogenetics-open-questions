module

public import SharedClusters.Compression
public import SharedClusters.Regions

@[expose] public section
namespace SharedClusters

noncomputable section

open Finset

open Relation
open scoped Classical

variable {X : Type*} [DecidableEq X] {H : Finset (Finset X)}
    {U A B C D : Finset X} {x y : X}

theorem under_band (hc : C ∈ band H U) (h : accessible H C D) :
    ∃ B ∈ band H U, D ⊆ B := by
  induction h with
  | refl => exact ⟨C,hc,subset_rfl⟩
  | @tail A D _ e ih =>
    obtain ⟨B,hb,hs⟩ := ih
    rcases e.2.2 with h|h
    · exact ⟨B,hb,h.trans hs⟩
    by_cases h' : D ⊆ B
    · exact ⟨B,hb,h'⟩
    have hcross : ¬ Compatible B D := by
      rintro (hd|hd|hd)
      · exact h (Or.inl (hs.trans hd))
      · exact h' hd
      · exact h (Or.inr (Or.inr (hd.mono_left hs)))
    have hB := (mem_band.mp hb).1
    exact ⟨D,(band_component hb).mpr ⟨.single ⟨hB,e.2.1,Or.inr hcross⟩,
      .single ⟨e.2.1,hB,Or.inr (fun he => hcross (compatible_symm he))⟩⟩,subset_rfl⟩

theorem band_cover (hu : U ∈ branching H) : blockUnion (band H U) = U := by
  apply subset_antisymm
  · intro x hx
    obtain ⟨B,hb,hx⟩ := mem_biUnion.mp hx
    exact (mem_band.mp hb).2.2.1 hx
  · obtain ⟨C,hc⟩ := mem_branching.mp hu
    obtain ⟨_,rfl,_⟩ := mem_band.mp hc
    intro x hx
    obtain ⟨D,_,h,hx⟩ := mem_enclosure.mp hx
    obtain ⟨B,hb,hs⟩ := under_band hc h
    exact mem_biUnion.mpr ⟨B,hb,hs hx⟩

theorem band_size (hc : C ∈ band H U) : 2 ≤ C.card := by
  obtain ⟨x,hx⟩ := nonempty_band_member hc
  obtain ⟨hC,rfl,_⟩ := mem_band.mp hc
  by_contra! h
  apply (band_iff hC).mp hc
  intro D _
  have he : C = {x} := by
    apply subset_antisymm _ (singleton_subset_iff.mpr hx)
    exact fun y hy => mem_singleton.mpr (card_le_one.mp (by omega) y hy x hx)
  rw [he]
  exact compatible_symm (compatible_singleton _ _)

theorem exit_below (hc : C ∈ band H U) (ha : A ∈ H) (hs : A ⊆ C) (hn : A ∉ band H U) :
    enclosure H A ⊂ U := by
  obtain ⟨hC,rfl,hsub⟩ := mem_band.mp hc
  have hle := enclosure_mono (ReflTransGen.single (show forces H C A from ⟨hC,ha,Or.inl hs⟩))
  exact ⟨hle,fun h => hn (mem_band.mpr ⟨ha,subset_antisymm hle h,hs.trans hsub.1,
    fun h' => hsub.2 (h'.trans hs)⟩)⟩

variable [Fintype X] {F : Finset (Finset (Finset X))}

theorem exits_cover (hf : Forest F) (hu : U ∈ branching (F.biUnion id)) (hx : x ∈ U) :
    ∃ T : PhyloTree X, T.clades ∈ F ∧ ∃ C ∈ band (F.biUnion id) U,
      C ∈ T.clades ∧ ∃ A, Child T C A ∧ x ∈ A ∧ A ∉ band (F.biUnion id) U := by
  rw [← band_cover hu] at hx
  obtain ⟨B,hb,hx⟩ := mem_biUnion.mp hx
  let K := profile (F.biUnion id) U x
  have hB : B ∈ K := mem_profile.mpr ⟨hb,hx⟩
  obtain ⟨C,hc,hm⟩ := K.exists_min_image card ⟨B,hB⟩
  obtain ⟨hC,hxc⟩ := mem_profile.mp hc
  obtain ⟨T,ht,hct⟩ := clade_occurrence hf (mem_band.mp hC).1
  obtain ⟨A,ha,hxa⟩ := leaf_in_child T hct (band_size hC) hxc
  exact ⟨T,ht,C,hC,hct,A,ha,hxa,fun hh =>
    not_lt.mpr (hm _ (mem_profile.mpr ⟨hh,hxa⟩)) (card_lt_card ha.2.1)⟩

theorem nearest_exists {T : PhyloTree X} (hc : C ∈ T.clades) (hp : C ∈ profile H U x) :
    ∃ B, Nearest T H U x B := by
  let K := T.clades ∩ profile H U x
  have h : C ∈ K := mem_inter.mpr ⟨hc,hp⟩
  obtain ⟨B,hb,hm⟩ := K.exists_min_image card ⟨C,h⟩
  obtain ⟨hB,hB'⟩ := mem_inter.mp hb
  refine ⟨B,hB,hB',fun D hd hp' => ?_⟩
  rcases T.laminar _ hB _ hd with hs|hs|hs
  · exact hs
  · exact (eq_of_subset_of_card_le hs (hm D (mem_inter.mpr ⟨hd,hp'⟩))).ge
  · exact False.elim (disjoint_left.mp hs (mem_profile.mp hB').2 (mem_profile.mp hp').2)

theorem nearest_unique {T : PhyloTree X} (hb : Nearest T H U x B) (hc : Nearest T H U x C) :
    B = C := by
  exact subset_antisymm (hb.2.2 _ hc.1 hc.2.1) (hc.2.2 _ hb.1 hb.2.1)

theorem nearest_mono (hf : Forest F)
    (h : ∀ T : PhyloTree X, T.clades ∈ F → ∀ B,
      Nearest T (F.biUnion id) U x B → Nearest T (F.biUnion id) U y B) :
    profile (F.biUnion id) U x ⊆ profile (F.biUnion id) U y := by
  intro C hc
  have hC := (mem_profile.mp hc).1
  obtain ⟨T,ht,hct⟩ := clade_occurrence hf (mem_band.mp hC).1
  obtain ⟨B,hb⟩ := nearest_exists hct hc
  exact mem_profile.mpr ⟨hC,hb.2.2 C hct hc (mem_profile.mp (h T ht B hb).2.1).2⟩

theorem profile_by_nearest (hf : Forest F) :
    profile (F.biUnion id) U x = profile (F.biUnion id) U y ↔
      ∀ T : PhyloTree X, T.clades ∈ F → ∀ B,
        Nearest T (F.biUnion id) U x B ↔ Nearest T (F.biUnion id) U y B := by
  constructor
  · intro h T _ B
    simp only [Nearest,h]
  · intro h
    exact subset_antisymm (nearest_mono hf (fun T ht B => (h T ht B).mp))
      (nearest_mono hf (fun T ht B => (h T ht B).mpr))

theorem lower_shell_ready {P : Finset (Finset X)} (hu : U ∈ shells H) (hp : BlockPartition H P)
    (hn : Unresolved P U) (hl : ∀ D ∈ shells H, D ⊂ U → ¬ Unresolved P D)
    (hb : B ∈ P) (hx : x ∈ B) (hu' : x ∈ U) :
    Available H U B ∧ B ⊆ region H U x := by
  have hs : B ⊂ U := by
    refine ⟨?_,fun h => hn ⟨_,hb,h⟩⟩
    rcases (shell_strong hu).2 B (hp.2.2.2 B hb) with h|h|h
    · exact False.elim (hn ⟨_,hb,h⟩)
    · exact h
    · exact False.elim (disjoint_left.mp h hu' hx)
  refine ⟨⟨hs,?_⟩,soft_region (hp.2.2.2 B hb) hs hx⟩
  intro D hd hdu hbd
  apply hl D hd hdu
  rintro ⟨C,hc,hc'⟩
  exact hbd.2 ((blocks_equal_of_meet hp hb hc hx (hc' (hbd.1 hx))).symm ▸ hc')

end

end SharedClusters

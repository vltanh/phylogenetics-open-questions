module

public import SharedClusters.Regions

@[expose] public section
namespace SharedClusters

noncomputable section

open Finset

open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]
    {H P A : Finset (Finset X)} {U D B C : Finset X}

theorem union_unresolved (hp : BlockPartition H P) (ha : A ⊆ P) (hc : 2 ≤ A.card) :
    Unresolved P (blockUnion A) := by
  rintro ⟨B,hb,h⟩
  have hsub : A ⊆ {B} := by
    intro C hC
    obtain ⟨x,hx⟩ := hp.1 _ (ha hC)
    exact mem_singleton.mpr (blocks_equal_of_meet hp (ha hC) hb hx (h (subset_blockUnion hC hx)))
  have := card_le_card hsub
  rw [card_singleton] at this
  omega

theorem block_strict (hp : BlockPartition H P) (ha : Legal H P A)
    (hb : B ∈ A) : B ⊂ blockUnion A := by
  exact ⟨subset_blockUnion hb, fun h => union_unresolved hp ha.1 ha.2.1 ⟨_,ha.1 hb,h⟩⟩

theorem unresolved_projection (hp : BlockPartition H P) (hu : Strong H U)
    (hn : Unresolved P U) :
    blockUnion (P.filter fun B => B ⊆ U) = U := by
  ext x
  constructor
  · intro hx
    obtain ⟨B,hb,hx⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hb).2 hx
  · intro hx
    have h : x ∈ P.biUnion id := hp.2.2.1.symm ▸ mem_univ x
    obtain ⟨B,hb,hx'⟩ := mem_biUnion.mp h
    rcases hu.2 B (hp.2.2.2 B hb) with hs | hs | hs
    · exact False.elim (hn ⟨B,hb,hs⟩)
    · exact mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨hb,hs⟩,hx'⟩
    · exact False.elim (disjoint_left.mp hs hx hx')

theorem minimal_strong (hp : BlockPartition H P) (ha : Minimal H P A)
    (hu : Strong H U) (hn : Unresolved P U) (hs : U ⊆ blockUnion A) :
    U = blockUnion A := by
  let F := P.filter fun B => B ⊆ U
  have hf : F ⊆ P := filter_subset _ _
  have he : blockUnion F = U := unresolved_projection hp hu hn
  have hfa := (blockUnion_subset_iff hp hf ha.1.1).mp (he ▸ hs)
  have hc : 2 ≤ F.card := by
    by_contra! h
    rcases Nat.eq_zero_or_pos F.card with hz|hz
    · rw [card_eq_zero.mp hz] at he
      have hu0 : U = ∅ := by simp [← he,blockUnion]
      obtain ⟨B,hb⟩ := card_pos.mp (show 0 < A.card from lt_of_lt_of_le (by decide) ha.1.2.1)
      exact hn ⟨B,ha.1.1 hb,by simp [hu0]⟩
    · obtain ⟨B,hb⟩ := card_eq_one.mp (show F.card = 1 by omega)
      rw [hb] at he
      have : B = U := by simpa [blockUnion] using he
      exact hn ⟨B,hf (by simp [hb]), this.ge⟩
  have h := ha.2 F ⟨hf,hc,he.symm ▸ hu.1⟩ hfa
  exact he.symm.trans (congrArg blockUnion h)

theorem no_between (hp : BlockPartition H P) (ha : Minimal H P A) (hb : B ∈ A)
    (hd : Strong H D) (hbd : B ⊂ D) : blockUnion A ⊆ D := by
  obtain ⟨x,hx⟩ := hp.1 B (ha.1.1 hb)
  rcases hd.2 _ ha.1.2.2 with h|h|h
  · have hn : Unresolved P D := by
      rintro ⟨E,he,hde⟩
      have hbe := blocks_equal_of_meet hp (ha.1.1 hb) he hx (hde (hbd.1 hx))
      exact hbd.2 (hbe.symm ▸ hde)
    exact (minimal_strong hp ha hd hn h).symm.le
  · exact h
  · exact False.elim (disjoint_left.mp h (hbd.1 hx) (subset_blockUnion hb hx))

theorem smallest_shell (H : Finset (Finset X)) (S : Finset X) :
    ∃ U ∈ shells H, S ⊆ U ∧ ∀ D ∈ shells H, D ⊂ U → ¬ S ⊆ D := by
  let F := (shells H).filter (fun U => S ⊆ U)
  have h : univ ∈ F := mem_filter.mpr ⟨mem_insert_self _ _,subset_univ _⟩
  obtain ⟨U,hu,hmin⟩ := F.exists_min_image card ⟨univ,h⟩
  obtain ⟨hU,hS⟩ := mem_filter.mp hu
  exact ⟨U,hU,hS,fun D hd hd' hsub =>
    not_lt.mpr (hmin D (mem_filter.mpr ⟨hd,hsub⟩)) (card_lt_card hd')⟩

theorem minimal_available (hp : BlockPartition H P) (ha : Minimal H P A)
    (hs : blockUnion A ⊆ U) (hm : ∀ D ∈ shells H, D ⊂ U → ¬ blockUnion A ⊆ D)
    (hb : B ∈ A) : Available H U B := by
  have h := block_strict hp ha.1 hb
  exact ⟨⟨h.1.trans hs, fun he => h.2 (hs.trans he)⟩,fun D hd hd' hbd =>
    hm D hd hd' (no_between hp ha hb (shell_strong hd) hbd)⟩

theorem available_group (hp : BlockPartition H P) (ha : A ⊆ P) (hu : U ∈ shells H)
    (hav : ∀ B ∈ A, Available H U B) {Z : Finset X} (hz : Z ∈ regions H U)
    (hs : blockUnion A ⊆ Z) : Soft H (blockUnion A) := by
  apply group_soft hu hz hs
  intro D hd hd' x hx hxd
  obtain ⟨B,hb,hxb⟩ := mem_biUnion.mp hx
  rcases (shell_strong hd).2 B (hp.2.2.2 B (ha hb)) with h|h|h
  · exact h.trans (subset_blockUnion hb)
  · by_contra hn
    exact (hav B hb).2 D hd hd' ⟨h,fun he => hn (he.trans (subset_blockUnion hb))⟩
  · exact False.elim (disjoint_left.mp h hxd hxb)

theorem ready_pair_minimal (hp : BlockPartition H P) (hb : B ∈ P)
    (hc : C ∈ P) (hne : B ≠ C) (hr : PairReady H B C) : Minimal H P {B,C} := by
  obtain ⟨U,hu,hb',hc',Z,hz,hs,ht⟩ := hr
  have ha : ({B,C} : Finset _) ⊆ P := by simp [insert_subset_iff,hb,hc]
  have hav : ∀ D ∈ ({B,C} : Finset _), Available H U D := by simp [hb',hc']
  refine pair_minimal ⟨ha,by simp [hne],available_group hp ha hu hav hz ?_⟩ (by simp [hne])
  simpa [blockUnion] using (union_subset hs ht)

theorem whole_is_regions (hp : BlockPartition H P) (ha : Minimal H P A)
    (hu : blockUnion A ∈ branching H) : A = regions H (blockUnion A) := by
  have h := shell_strong (branching_shell hu)
  have hsub : A ⊆ regions H (blockUnion A) := by
    intro B hb
    obtain ⟨x,hx⟩ := hp.1 _ (ha.1.1 hb)
    have hz := region_member H (subset_blockUnion hb hx)
    have hs := soft_region (hp.2.2.2 B (ha.1.1 hb)) (block_strict hp ha.1 hb) hx
    have he : B = region H (blockUnion A) x := by
      apply subset_antisymm hs
      by_contra hn
      exact (region_proper hu hz).2 (no_between hp ha hb (region_strong h hz) ⟨hs,hn⟩)
    exact he.symm ▸ hz
  apply subset_antisymm hsub
  intro Z hz
  obtain ⟨x,hx⟩ := region_nonempty hz
  obtain ⟨B,hb,hxb⟩ := mem_biUnion.mp (region_subset hz hx)
  rw [(region_unique hz hx).trans (region_unique (hsub hb) hxb).symm]
  exact hb

theorem regions_minimal (hp : BlockPartition H P) (hu : U ∈ branching H)
    (hs : regions H U ⊆ P) : Minimal H P (regions H U) := by
  have hk := many_regions hu
  refine ⟨⟨hs,by omega,by rw [regions_cover]; exact (shell_strong (branching_shell hu)).1⟩,?_⟩
  intro F hf hsub
  have hle := blockUnion_mono hsub
  rw [regions_cover] at hle
  by_cases h : U ⊆ blockUnion F
  · exact blockUnion_injective hp hf.1 hs ((subset_antisymm hle h).trans (regions_cover _ _).symm)
  obtain ⟨Z,hz⟩ := card_pos.mp (show 0 < F.card from lt_of_lt_of_le (by decide) hf.2.1)
  obtain ⟨x,hx⟩ := region_nonempty (hsub hz)
  have ht := soft_region hf.2.2 ⟨hle,h⟩ (subset_blockUnion hz hx)
  rw [← region_unique (hsub hz) hx] at ht
  exact False.elim (union_unresolved hp hf.1 hf.2.1 ⟨Z,hf.1 hz,ht⟩)

theorem minimal_iff_ready (hp : BlockPartition H P) :
    Minimal H P A ↔ (∃ B ∈ P, ∃ C ∈ P, B ≠ C ∧ PairReady H B C ∧ A = {B,C}) ∨
      (∃ U ∈ branching H, A = regions H U ∧ A ⊆ P) := by
  constructor
  · intro ha
    by_cases h : blockUnion A ∈ branching H
    · exact Or.inr ⟨_,h,whole_is_regions hp ha h,ha.1.1⟩
    obtain ⟨U,hu,hs,hm⟩ := smallest_shell H (blockUnion A)
    obtain ⟨B,hb,C,hc,hne⟩ := one_lt_card.mp ha.1.2.1
    obtain ⟨x,hx⟩ := hp.1 _ (ha.1.1 hb)
    have hx' := subset_blockUnion hb hx
    have hz : blockUnion A ⊆ region H U x := by
      by_cases h' : U ⊆ blockUnion A
      · have hn : U ∉ branching H := by rwa [← subset_antisymm hs h']
        rw [uniform_region hn]
        exact hs
      exact soft_region ha.1.2.2 ⟨hs,h'⟩ hx'
    have hr : PairReady H B C := ⟨U,hu,minimal_available hp ha hs hm hb,
      minimal_available hp ha hs hm hc,_,region_member H (hs hx'),
      (subset_blockUnion hb).trans hz,(subset_blockUnion hc).trans hz⟩
    have hpair := ready_pair_minimal hp (ha.1.1 hb) (ha.1.1 hc) hne hr
    exact Or.inl ⟨B,ha.1.1 hb,C,ha.1.1 hc,hne,hr,
      (ha.2 _ hpair.1 (by simp [insert_subset_iff,hb,hc])).symm⟩
  · rintro (⟨B,hb,C,hc,hne,hr,rfl⟩|⟨U,hu,rfl,hs⟩)
    · exact ready_pair_minimal hp hb hc hne hr
    · exact regions_minimal hp hu hs

end

end SharedClusters

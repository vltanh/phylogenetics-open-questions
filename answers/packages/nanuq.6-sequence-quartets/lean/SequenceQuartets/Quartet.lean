module

public import SequenceQuartets.Anchor
public import Nanuq.Algorithm.NoILS

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace SequenceQuartets

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC
open PhyloNetwork PhyloNetwork.Level1 Nanuq

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}

omit [Fintype E] in
private theorem grove_iff_cluster (hN : N.IsPhylogenetic) {s : QuartetTree X} :
    GroveDisplays N s ↔
      ∃ c : N.ParentChoice, ∃ v, N.displayedCluster c v ∩ s.taxa ∈ s.val := by
  constructor
  · rintro ⟨D, hD, _, e, hse⟩
    obtain ⟨c, hc⟩ := Allman2023.InPassing.exists_parentChoice hD
    obtain ⟨A, ha, hA⟩ := Allman2023.InPassing.displays_displayedSides_of_splitOffAt hN c hc hse
    rcases mem_unroot.mp ha with ⟨h, _⟩ | ⟨h, _⟩
    · obtain ⟨_, v, rfl⟩ := mem_displayedClusters.mp h
      exact ⟨c, v, hA⟩
    · obtain ⟨_, v, hv⟩ := mem_displayedClusters.mp h
      refine ⟨c, v, ?_⟩
      rw [hv, show Aᶜ ∩ s.taxa = s.taxa \ (A ∩ s.taxa) from by
        ext x
        simp only [Finset.mem_sdiff, mem_compl, mem_inter]
        tauto]
      exact s.sdiff_mem hA
  · rintro ⟨c, v, hv⟩
    have h := s.card_of_mem hv
    have hn : N.displayedCluster c v ≠ ∅ := by
      intro he
      simp [he] at h
    have hu : N.displayedCluster c v ≠ univ := by
      intro he
      simp [he, s.card_taxa] at h
    exact NoILS.groveDisplays_of_displays hN c
      ⟨_, mem_unroot.mpr (Or.inl ⟨mem_displayedClusters.mpr ⟨hn, v, rfl⟩, hu⟩), hv⟩

omit [Fintype E] in
private theorem covers_rest (hN : N.IsPhylogenetic) {s : QuartetTree X} (hg : ¬ GroveDisplays N s)
    {P : Finset X} (hP : P ∈ s.val) {x : X} (hx : x ∈ s.taxa \ P)
    {c : N.ParentChoice} {v : V} (hpv : P ⊆ N.displayedCluster c v) (hxv : x ∉ N.displayedCluster c v) :
    s.taxa.erase x ⊆ N.displayedCluster c v := by
  intro y hy
  obtain ⟨hyx, hyq⟩ := mem_erase.mp hy
  by_contra hyv
  have hyP : y ∉ P := fun h => hyv (hpv h)
  have hxy : s.taxa \ P = {x, y} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hyq, hyP⟩)⟩) ?_
    rw [s.card_of_mem (s.sdiff_mem hP), card_pair hyx.symm]
  have htrace : N.displayedCluster c v ∩ s.taxa = P := by
    refine Subset.antisymm ?_ (subset_inter hpv (s.subset_taxa hP))
    intro z hz
    obtain ⟨hzv, hzq⟩ := mem_inter.mp hz
    by_contra hzP
    have hz' : z ∈ s.taxa \ P := mem_sdiff.mpr ⟨hzq, hzP⟩
    rw [hxy, mem_insert, mem_singleton] at hz'
    rcases hz' with rfl | rfl
    · exact hxv hzv
    · exact hyv hzv
  exact hg ((grove_iff_cluster hN).mpr ⟨c, v, htrace.symm ▸ hP⟩)

omit [Fintype E] in
private theorem of_anchor (hN : N.IsPhylogenetic) {s : QuartetTree X} (ha : Anchor N s.taxa)
    (hr : retains (supports N) s) : GroveDisplays N s := by
  by_contra hg
  obtain ⟨P, hP, hr⟩ := hr
  obtain ⟨R, hrq, h2, z, hz, e, hd, hn⟩ := ha
  have hmem : ∀ c : N.ParentChoice, R ⊆ N.displayedCluster c (N.graph.target e) :=
    fun c x hx => mem_displayedCluster_of_dominates hN c (hd x hx)
  have hnot : ∀ c : N.ParentChoice, z ∉ N.displayedCluster c (N.graph.target e) :=
    fun _ => notMem_displayedCluster_of_not_isBelow hn
  have hsome : ∃ x ∈ s.taxa \ P, ∀ c : N.ParentChoice,
      x ∈ N.displayedCluster c (N.graph.target e) := by
    by_cases h : R ⊆ P
    · have heq := eq_of_subset_of_card_le h (by rw [h2, s.card_of_mem hP])
      subst R
      have hzP : z ∉ P := fun h => hn (Dominates.isBelow hN (hd _ h))
      have hz' : z ∈ s.taxa \ P := mem_sdiff.mpr ⟨hz, hzP⟩
      obtain ⟨x, hx, hxz⟩ := exists_mem_ne (s := s.taxa \ P)
        (by rw [s.card_of_mem (s.sdiff_mem hP)]; decide) z
      exact ⟨x, hx, fun c => covers_rest hN hg hP hz' (hmem c) (hnot c)
        (mem_erase.mpr ⟨hxz, (mem_sdiff.mp hx).1⟩)⟩
    · obtain ⟨x, hx, hxP⟩ := not_subset.mp h
      exact ⟨x, mem_sdiff.mpr ⟨hrq hx, hxP⟩, fun c => hmem c hx⟩
  obtain ⟨x, hx, hxe⟩ := hsome
  obtain ⟨c, v, hpv, hxv⟩ := hr x hx
  obtain ⟨y, hy, hyx⟩ := exists_mem_ne (s := R) (by rw [h2]; decide) x
  have hrest := covers_rest hN hg hP hx hpv hxv
  have hyv := hrest (mem_erase.mpr ⟨hyx, hrq hy⟩)
  have hye := hmem c hy
  have hzx : z ≠ x := fun h => hnot c (h.symm ▸ hxe c)
  have hzv := hrest (mem_erase.mpr ⟨hzx, hz⟩)
  rcases ReachesOff.comparable hN (mem_displayedCluster.mp hyv) (mem_displayedCluster.mp hye) with h | h
  · exact hxv (mem_displayedCluster.mpr (h.trans (mem_displayedCluster.mp (hxe c))))
  · exact hnot c (mem_displayedCluster.mpr (h.trans (mem_displayedCluster.mp hzv)))

/-- Rooted triple queries decide each unrooted quartet tree in the grove. -/
theorem quartet_display (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (s : QuartetTree X) : retains (supports N) s ↔ GroveDisplays N s := by
  refine ⟨of_anchor hN (anchor_exists hN hBin hLevel s.card_taxa), ?_⟩
  intro hg
  obtain ⟨c, v, hv⟩ := (grove_iff_cluster hN).mp hg
  refine ⟨_, hv, fun x hx => ⟨c, v, inter_subset_left, ?_⟩⟩
  exact fun hm => (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨hm, (mem_sdiff.mp hx).1⟩)

end SequenceQuartets

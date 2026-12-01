import LCAWitness.SetWitness

namespace LCAWitness
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] [PartialOrder V]

theorem mem_cluster_iff {x v : V} : x ∈ cluster v ↔ IsLeaf x ∧ x ≤ v := by
  classical
  simp [cluster]

theorem subset_cluster_iff {A : Finset V} {v : V} :
    A ⊆ cluster v ↔ (∀ a ∈ A, IsLeaf a) ∧ CommonAncestor A v := by
  constructor
  · intro h
    exact ⟨fun a ha => (mem_cluster_iff.mp (h ha)).1,
      fun a ha => (mem_cluster_iff.mp (h ha)).2⟩
  · rintro ⟨hleaf, hca⟩ a ha
    exact mem_cluster_iff.mpr ⟨hleaf a ha, hca a ha⟩

theorem common_iff_subset {A : Finset V} (hleaf : ∀ a ∈ A, IsLeaf a) (v : V) :
    CommonAncestor A v ↔ A ⊆ cluster v := by
  exact ⟨fun h => subset_cluster_iff.mpr ⟨hleaf, h⟩,
    fun h => (subset_cluster_iff.mp h).2⟩

theorem minimal_common_below {A : Finset V} {w : V} (hca : CommonAncestor A w) :
    ∃ u, IsLCA A u ∧ u ≤ w := by
  classical
  let down (z : V) := univ.filter (fun t => t ≤ z)
  let candidates := univ.filter (fun u => CommonAncestor A u ∧ u ≤ w)
  have hn : candidates.Nonempty :=
    ⟨w, mem_filter.mpr ⟨mem_univ _, hca, le_rfl⟩⟩
  obtain ⟨u, hu, least⟩ := candidates.exists_min_image (fun z => (down z).card) hn
  have huc := (mem_filter.mp hu).2.1
  have huw := (mem_filter.mp hu).2.2
  refine ⟨u, ⟨huc, ?_⟩, huw⟩
  intro t htc htu
  by_contra hut
  have htcand : t ∈ candidates :=
    mem_filter.mpr ⟨mem_univ _, htc, htu.trans huw⟩
  have hdown : down t ⊂ down u := by
    refine ⟨?_, ?_⟩
    · intro z hz
      exact mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hz).2).trans htu⟩
    · intro hback
      have humem : u ∈ down u := mem_filter.mpr ⟨mem_univ _, le_rfl⟩
      exact hut (mem_filter.mp (hback humem)).2
  have hlt := card_lt_card hdown
  have hle := least t htcand
  omega

theorem unique_iff_unique_minimal {A : Finset V} {v : V} :
    IsUniqueLCA A v ↔ IsLCA A v ∧ ∀ w, IsLCA A w → w = v := by
  constructor
  · intro h
    refine ⟨⟨h.1, fun w hw _ => h.2 w hw⟩, ?_⟩
    intro w hw
    have hvw : v ≤ w := h.2 w hw.1
    exact le_antisymm (hw.2 v h.1 hvw) hvw
  · rintro ⟨hv, huniq⟩
    refine ⟨hv.1, ?_⟩
    intro w hw
    obtain ⟨u, hu, huw⟩ := minimal_common_below hw
    simpa [huniq u hu] using huw

theorem lca_witness_iff (v : V) (A : Finset V) :
    Witness (cluster v) (lcaObstructions v) A ↔ LeafWitness false v A := by
  classical
  constructor
  · rintro ⟨hne, hsub, hex⟩
    have hleaf := (subset_cluster_iff.mp hsub).1
    have hca := (subset_cluster_iff.mp hsub).2
    refine ⟨hne, hleaf, hca, ?_⟩
    intro w hw hwv
    by_contra hvw
    have hlt : w < v := lt_of_le_not_ge hwv hvw
    have hmem : cluster w ∈ lcaObstructions v :=
      mem_image.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, hlt⟩, rfl⟩
    exact hex (cluster w) hmem ((common_iff_subset hleaf w).mp hw)
  · rintro ⟨hne, hleaf, hca, hmin⟩
    refine ⟨hne, (common_iff_subset hleaf v).mp hca, ?_⟩
    intro D hD hAD
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hD
    have hlt : w < v := (mem_filter.mp hw).2
    have hvw := hmin w ((common_iff_subset hleaf w).mpr hAD) hlt.le
    exact (not_le_of_gt hlt) hvw

theorem unique_witness_iff (v : V) (A : Finset V) :
    Witness (cluster v) (uniqueObstructions v) A ↔ LeafWitness true v A := by
  classical
  constructor
  · rintro ⟨hne, hsub, hex⟩
    have hleaf := (subset_cluster_iff.mp hsub).1
    have hca := (subset_cluster_iff.mp hsub).2
    refine ⟨hne, hleaf, hca, ?_⟩
    intro w hw
    by_contra hvw
    have hmem : cluster w ∈ uniqueObstructions v :=
      mem_image.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, hvw⟩, rfl⟩
    exact hex (cluster w) hmem ((common_iff_subset hleaf w).mp hw)
  · rintro ⟨hne, hleaf, hca, hleast⟩
    refine ⟨hne, (common_iff_subset hleaf v).mp hca, ?_⟩
    intro D hD hAD
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hD
    exact (mem_filter.mp hw).2 (hleast w ((common_iff_subset hleaf w).mpr hAD))

theorem leaf_witness_iff (unique : Bool) (v : V) (A : Finset V) :
    Witness (cluster v) (obstructions unique v) A ↔ LeafWitness unique v A := by
  cases unique
  · exact lca_witness_iff v A
  · exact unique_witness_iff v A

theorem obstructions_subset (unique : Bool) (v : V) :
    obstructions unique v ⊆ clusters (V := V) := by
  classical
  cases unique <;> intro D hD
  · obtain ⟨w, _, rfl⟩ := mem_image.mp hD
    exact mem_image.mpr ⟨w, mem_univ _, rfl⟩
  · obtain ⟨w, _, rfl⟩ := mem_image.mp hD
    exact mem_image.mpr ⟨w, mem_univ _, rfl⟩

/-- Every existing source-model witness contains a bounded witness.  This
applies to arbitrary finite DAGs, not only to regular or rooted networks. -/
theorem leaf_witness_bound (unique : Bool) (v : V) {A : Finset V}
    (h : LeafWitness unique v A) :
    ∃ W ⊆ A, LeafWitness unique v W ∧
      W.card ≤ max 2 (overlapNumber (clusters (V := V))) := by
  have hw := (leaf_witness_iff unique v A).mpr h
  obtain ⟨W, hWA, hW, hcard⟩ := exists_small_witness hw
  refine ⟨W, hWA, (leaf_witness_iff unique v W).mp hW, ?_⟩
  exact hcard.trans (max_le_max_left 2 (overlapNumber_mono (obstructions_subset unique v)))

/-- The stronger inclusion-minimal version of the source-model bound. -/
theorem minimal_leaf_witness_bound (unique : Bool) (v : V) {A : Finset V}
    (h : LeafWitness unique v A)
    (hminimal : ∀ a ∈ A, ¬ LeafWitness unique v (A.erase a)) :
    A.card ≤ max 2 (overlapNumber (clusters (V := V))) := by
  have hm : MinimalWitness (cluster v) (obstructions unique v) A := by
    refine ⟨(leaf_witness_iff unique v A).mpr h, ?_⟩
    intro a ha hw
    exact hminimal a ha ((leaf_witness_iff unique v (A.erase a)).mp hw)
  exact (minimal_witness_bound hm).trans
    (max_le_max_left 2 (overlapNumber_mono (obstructions_subset unique v)))

end LCAWitness

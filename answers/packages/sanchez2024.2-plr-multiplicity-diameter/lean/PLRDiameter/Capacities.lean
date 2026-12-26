module

public import PLRDiameter.Upper

@[expose] public section

namespace PLRDiameter

variable {G : Type}

theorem root_not_leaf {S : Finset Path} (hS : Species S) (hn : 2 ≤ S.card) : [] ∉ S := by
  intro h
  have hs : S ⊆ {[]} := by
    intro s hs
    have he := hS.2.1 [] h s hs (List.nil_prefix)
    simp [← he]
  have hc := Finset.card_le_card hs
  simp only [Finset.card_singleton] at hc
  omega

theorem leaves_subset_edges {S : Finset Path} (hroot : [] ∉ S) : S ⊆ speciesEdges S := by
  intro s hs
  apply Finset.mem_erase.mpr
  constructor
  · intro he
    exact hroot (he ▸ hs)
  · exact (mem_speciesNodes S s).mpr ⟨s, hs, List.prefix_refl _⟩

theorem leaf_ancestor_filter {S : Finset Path} (hS : Species S) {s : Path} (hs : s ∈ S) :
    S.filter (fun p => p.IsPrefix s) = {s} := by
  ext p
  constructor
  · intro hp
    obtain ⟨hpS, hp⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_singleton.mpr (hS.2.1 p hpS s hs hp)
  · intro hp
    have he := Finset.mem_singleton.mp hp
    subst p
    exact Finset.mem_filter.mpr ⟨hs, List.prefix_refl _⟩

theorem sum_leaf_geneCount {S : Finset Path} (hS : Species S) (σ : G → Path)
    (genes : List G) (hs : ∀ g ∈ genes, σ g ∈ S) :
    (∑ p ∈ S, geneCount σ genes p) = genes.length := by
  have hc := finite_list_double_count genes S (fun g p => decide (p.IsPrefix (σ g)))
  have hleft : (genes.map fun g =>
      (S.filter fun p => decide (p.IsPrefix (σ g))).card).sum = genes.length := by
    have he : genes.map (fun g =>
        (S.filter fun p => decide (p.IsPrefix (σ g))).card) = genes.map (fun _ => 1) := by
      apply List.map_congr_left
      intro g hg
      simpa [leaf_ancestor_filter hS (hs g hg)]
    rw [he]
    simp
  simpa only [geneCount] using hc.symm.trans hleft

theorem positive_leaf_filter {S : Finset Path} (hS : Species S) (σ : G → Path)
    (genes : List G) (hs : ∀ g ∈ genes, σ g ∈ S) :
    S.filter (fun p => 0 < geneCount σ genes p) = represented σ genes := by
  ext p
  constructor
  · intro hp
    obtain ⟨hpS, hpos⟩ := Finset.mem_filter.mp hp
    obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil (genes.filter fun g => decide (p.IsPrefix (σ g)))
      (List.length_pos_iff.mp hpos)
    obtain ⟨hgg, hgp⟩ := List.mem_filter.mp hg
    have he : p = σ g := hS.2.1 p hpS (σ g) (hs g hgg) (by simpa using hgp)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, hgg, he.symm⟩)
  · intro hp
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    apply Finset.mem_filter.mpr
    constructor
    · exact hs g hg
    · apply List.length_pos_iff.mpr
      intro he
      have hm : g ∈ genes.filter (fun x => decide ((σ g).IsPrefix (σ x))) :=
        List.mem_filter.mpr ⟨hg, by simp⟩
      simpa [he] using hm

theorem leaf_capacity_identity {S : Finset Path} (hS : Species S) (σ : G → Path)
    (genes : List G) (hs : ∀ g ∈ genes, σ g ∈ S) :
    (∑ p ∈ S, capacity σ genes p) + (represented σ genes).card = genes.length := by
  have hsum : (∑ p ∈ S, (capacity σ genes p +
      (if 0 < geneCount σ genes p then 1 else 0))) = ∑ p ∈ S, geneCount σ genes p := by
    apply Finset.sum_congr rfl
    intro p hp
    unfold capacity
    split <;> omega
  rw [Finset.sum_add_distrib, Finset.sum_boole, positive_leaf_filter hS σ genes hs,
    sum_leaf_geneCount hS σ genes hs] at hsum
  exact hsum

theorem represented_pos {σ : G → Path} {genes : List G}
    (h : genes ≠ []) : 0 < (represented σ genes).card := by
  obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil genes h
  exact Finset.card_pos.mpr ⟨σ g, List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, hg, rfl⟩)⟩

/-- The two equivalent forms of the sharp combined capacity. -/
theorem K_eq_J_add_represented_sub_one {S : Finset Path} (hS : Species S)
    (hroot : [] ∉ S) (σ : G → Path) (genes : List G)
    (hgenes : genes ≠ []) (hs : ∀ g ∈ genes, σ g ∈ S) :
    K S σ genes = J S σ genes + (represented σ genes).card - 1 := by
  have he := Finset.sum_sdiff (f := capacity σ genes) (leaves_subset_edges hroot)
  have hc := leaf_capacity_identity hS σ genes hs
  have hm : 0 < genes.length := List.length_pos_iff.mpr hgenes
  unfold K J internalSpeciesEdges
  omega

end PLRDiameter

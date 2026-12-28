import MdcTriplets.Defs

namespace MdcTriplets
open MdcKernel Finset

variable {Taxon : Type*} [DecidableEq Taxon]

theorem restriction_properties (sample : Finset Taxon) (s : MdcKernel.Tree Taxon) (valid : Valid s) :
    match restrict sample s with
    | none => leaves s ∩ sample = ∅
    | some t => Valid t ∧ leaves t = leaves s ∩ sample := by
  induction s with
  | leaf x =>
      by_cases hx : x ∈ sample <;> simp [restrict, Valid, leaves, hx]
  | node l r ihl ihr =>
      obtain ⟨hl, hr, disj⟩ := valid
      specialize ihl hl
      specialize ihr hr
      cases e₁ : restrict sample l <;> cases e₂ : restrict sample r <;>
        rw [e₁] at ihl <;> rw [e₂] at ihr
      · simp [restrict, e₁, e₂, leaves, Finset.union_inter_distrib_right, ihl, ihr]
      · simpa [restrict, e₁, e₂, leaves, Finset.union_inter_distrib_right, ihl] using ihr
      · simpa [restrict, e₁, e₂, leaves, Finset.union_inter_distrib_right, ihr] using ihl
      · obtain ⟨vl, el⟩ := ihl
        obtain ⟨vr, er⟩ := ihr
        simp only [restrict, e₁, e₂, Valid, leaves, Finset.union_inter_distrib_right]
        refine ⟨⟨vl, vr, ?_⟩, by rw [el, er]⟩
        rw [el, er]
        exact disj.mono Finset.inter_subset_left Finset.inter_subset_left

theorem complete_restriction (s : MdcKernel.Tree Taxon) (valid : Valid s) (sample : Finset Taxon)
    (inside : sample ⊆ leaves s) (nonempty : sample.Nonempty) :
    ∃ t, restrict sample s = some t ∧ Valid t ∧ leaves t = sample := by
  have h := restriction_properties sample s valid
  cases hs : restrict sample s with
  | none =>
      rw [hs, inter_eq_right.mpr inside] at h
      exact (nonempty.ne_empty h).elim
  | some t =>
      rw [hs, inter_eq_right.mpr inside] at h
      exact ⟨t, rfl, h⟩

theorem singleton_clade (s : MdcKernel.Tree Taxon) (x : Taxon) (present : x ∈ leaves s) :
    {x} ∈ clades s := by
  induction s with
  | leaf a => simpa [leaves, clades] using present
  | node l r ihl ihr =>
      rcases Finset.mem_union.mp present with hl | hr
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (ihl hl))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (ihr hr))

theorem lineages_le_card (g : MdcKernel.Tree Taxon) (valid : Valid g) (block : Finset Taxon) :
    lineages g block ≤ (leaves g ∩ block).card := by
  induction g with
  | leaf x =>
      by_cases hx : x ∈ block <;> simp [lineages, leaves, hx]
  | node l r ihl ihr =>
      obtain ⟨vl, vr, disj⟩ := valid
      by_cases all : leaves l ∪ leaves r ⊆ block
      · have eq : (leaves l ∪ leaves r) ∩ block = leaves l ∪ leaves r := inter_eq_left.mpr all
        have pos := card_pos.mpr ((leaves_nonempty l).mono
          (Finset.subset_union_left : leaves l ⊆ leaves l ∪ leaves r))
        simpa [lineages, leaves, all, eq] using pos
      · have sep := disj.mono (Finset.inter_subset_left (s₁ := leaves l) (s₂ := block))
          (Finset.inter_subset_left (s₁ := leaves r) (s₂ := block))
        simpa [lineages, leaves, all, Finset.union_inter_distrib_right, card_union_of_disjoint sep]
          using Nat.add_le_add (ihl vl) (ihr vr)

theorem triplet_proper_pair (s : MdcKernel.Tree Taxon) (valid : Valid s) (three : (leaves s).card = 3) :
    (properPairs s).card = 1 := by
  let singles : Finset (Finset Taxon) := (leaves s).image (fun x => {x})
  have oneCard : singles.card = 3 := by
    rw [Finset.card_image_of_injective]
    · exact three
    · intro x y xy
      simpa using xy
  have rootNotSingle : leaves s ∉ singles := by
    intro h
    obtain ⟨x, hx, eq⟩ := mem_image.mp h
    simp [← eq] at three
  have excluded : insert (leaves s) singles ⊆ clades s := by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact root_mem_clades s
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      exact singleton_clade s x hx
  have pairSet : properPairs s = clades s \ insert (leaves s) singles := by
    ext block
    simp only [properPairs, mem_filter, mem_sdiff]
    constructor
    · rintro ⟨hb, hc⟩
      refine ⟨hb, ?_⟩
      intro hex
      rcases mem_insert.mp hex with rfl | hS
      · omega
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp hS
        simp at hc
    · rintro ⟨hb, hc⟩
      refine ⟨hb, ?_⟩
      have pos := card_pos.mpr (clade_nonempty s hb)
      have leq := card_le_card (clade_subset s hb)
      have n₁ : block.card ≠ 1 := by
        intro e
        obtain ⟨x, rfl⟩ := card_eq_one.mp e
        have hx := clade_subset s hb (mem_singleton_self x)
        exact hc (mem_insert_of_mem (mem_image.mpr ⟨x, hx, rfl⟩))
      have n₃ : block.card ≠ 3 := by
        intro e
        have eq := eq_of_subset_of_card_le (clade_subset s hb) (by omega)
        exact hc (mem_insert.mpr (Or.inl eq))
      omega
  rw [pairSet, card_sdiff_of_subset excluded, card_insert_of_notMem rootNotSingle, oneCard]
  have h := clades_card s valid
  omega

theorem complete_triplet_cost (g s : MdcKernel.Tree Taxon) (vg : Valid g) (vs : Valid s)
    (same : leaves s = leaves g) (three : (leaves s).card = 3) :
    dc g s = if clades s = clades g then 0 else 1 := by
  have support : dc g s = ∑ block ∈ properPairs s, extra g block := by
    unfold dc
    symm
    apply sum_subset (filter_subset _ _)
    intro block hb outside
    have notPair : block.card ≠ 2 := fun eq => outside (mem_filter.mpr ⟨hb, eq⟩)
    have pos := card_pos.mpr (clade_nonempty s hb)
    have bounded := card_le_card (clade_subset s hb)
    have isSingleOrFull : block.card = 1 ∨ block.card = 3 := by omega
    rcases isSingleOrFull with one | full
    · obtain ⟨x, rfl⟩ := card_eq_one.mp one
      have xg : x ∈ leaves g := same ▸ clade_subset s hb (mem_singleton_self x)
      rw [extra, lineages_clade g vg (singleton_clade g x xg)]
      decide
    · have eq : block = leaves s := eq_of_subset_of_card_le (clade_subset s hb) (by omega)
      rw [eq, same, extra, lineages_clade g vg (root_mem_clades g)]
      decide
  have bound : dc g s ≤ 1 := by
    rw [support]
    calc
      _ ≤ ∑ _ ∈ properPairs s, (1 : ℕ) := by
        apply sum_le_sum
        intro a ha
        rw [extra]
        have le := lineages_le_card g vg a
        have hc := (mem_filter.mp ha).2
        have eq : leaves g ∩ a = a :=
          inter_eq_right.mpr (same ▸ clade_subset s (mem_filter.mp ha).1)
        rw [eq, hc] at le
        omega
      _ = 1 := by simp [triplet_proper_pair s vs three]
  have zero := dc_zero_iff_clades g s vg vs same
  split_ifs with eq
  · exact zero.mpr eq
  · exact Nat.le_antisymm bound (Nat.one_le_iff_ne_zero.mpr (fun e => eq (zero.mp e)))

theorem induced_triplet_cost (g s : MdcKernel.Tree Taxon) (vg : Valid g) (vs : Valid s)
    (sub : leaves g ⊆ leaves s) (three : (leaves g).card = 3) :
    inducedCost g s = tripletPenalty g s := by
  obtain ⟨r, rr, vr, eq⟩ := complete_restriction s vs (leaves g) sub (leaves_nonempty g)
  simpa [inducedCost, tripletPenalty, rr] using complete_triplet_cost g r vg vr eq (eq ▸ three)

theorem exact_total (genes : List (MdcKernel.Tree Taxon)) (s : MdcKernel.Tree Taxon) (vs : Valid s)
    (profile : ∀ g ∈ genes, Valid g ∧ leaves g ⊆ leaves s ∧ (leaves g).card = 3) :
    sparseCost genes s = totalInconsistency genes s := by
  unfold sparseCost totalInconsistency
  congr 1
  apply List.map_congr_left
  intro g hg
  obtain ⟨vg, sub, three⟩ := profile g hg
  exact induced_triplet_cost g s vg vs sub three

end MdcTriplets

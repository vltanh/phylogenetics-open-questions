module
public import FastMulRFS.Defs

@[expose] public section

namespace FastMulRFS

variable {α γ : Type*} [DecidableEq α] [DecidableEq γ]

theorem bd_taxa_map (f : α → γ) (t : BDTree α) :
    (t.map f).taxa = t.taxa.image f := by
  induction t with
  | empty => simp [BDTree.map, BDTree.taxa]
  | tip a => simp [BDTree.map, BDTree.taxa]
  | fork l r ihl ihr => simp [BDTree.map, BDTree.taxa, ihl, ihr, Finset.image_union]

/-- Any edge internal to a one-species terminal genealogy has a side with
at most one species, so it cannot contribute a nontrivial compressed split. Formal part of `lem:boundary`. -/
theorem bd_monochromatic_cuts (a : α) (t : BDTree α)
    (ht : t.taxa ⊆ {a}) (outside : Finset α) : t.cuts outside = ∅ := by
  induction t generalizing outside with
  | empty => rfl
  | tip b => rfl
  | fork l r ihl ihr =>
    have hl : l.taxa ⊆ {a} := Finset.Subset.trans Finset.subset_union_left ht
    have hr : r.taxa ⊆ {a} := Finset.Subset.trans Finset.subset_union_right ht
    have hcard : (l.taxa ∪ r.taxa).card ≤ 1 := by
      simpa only [BDTree.taxa, Finset.card_singleton] using Finset.card_le_card ht
    have hsmall : ¬ 2 ≤ (l.taxa ∪ r.taxa).card := by omega
    simp [BDTree.cuts, BDTree.cut, hsmall, ihl hl, ihr hr]

theorem boundary_taxa_erasure {s : GeneTree α} (h : BoundaryHistory s) :
    h.observed.taxa = h.erased.taxa := by
  induction h with
  | extinct s => rfl
  | terminal a copies =>
    by_cases hc : copies.taxa.Nonempty
    · simpa [BoundaryHistory.observed, BoundaryHistory.erased, hc, BDTree.taxa,
        bd_taxa_map] using Finset.image_const hc a
    · have he : copies.taxa = ∅ := Finset.not_nonempty_iff_eq_empty.mp hc
      simp [BoundaryHistory.observed, BoundaryHistory.erased, BDTree.taxa,
        bd_taxa_map, he]
  | speciation l r ihl ihr =>
    simp [BoundaryHistory.observed, BoundaryHistory.erased, BDTree.taxa, ihl, ihr]

/-- Arbitrary terminal copy trees
compress to exactly the same internal split set as a loss-only pruning. Formal part of `lem:boundary`. -/
theorem boundary_compression_erasure {s : GeneTree α}
    (h : BoundaryHistory s) (outside : Finset α) :
    h.observed.cuts outside = h.erased.cuts outside := by
  induction h generalizing outside with
  | extinct s => rfl
  | terminal a copies =>
    have hmono : (copies.map (fun _ => a)).taxa ⊆ {a} := by
      rw [bd_taxa_map]
      intro b hb
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hb
      simp
    have hz := bd_monochromatic_cuts a (copies.map (fun _ => a)) hmono outside
    by_cases hc : copies.taxa.Nonempty <;>
      simpa [BoundaryHistory.observed, BoundaryHistory.erased, hc, BDTree.cuts] using hz
  | speciation l r ihl ihr =>
    simp only [BoundaryHistory.observed, BoundaryHistory.erased, BDTree.cuts]
    rw [boundary_taxa_erasure l, boundary_taxa_erasure r, ihl, ihr]

/-- Formal part of `lem:boundary`. -/
theorem boundary_erasure_prunes {α : Type*} [DecidableEq α] {s : GeneTree α} (h : BoundaryHistory s) :
    BDPrunes h.erased s := by
  induction h with
  | extinct s => exact BDPrunes.extinct s
  | terminal a copies =>
    by_cases hc : copies.taxa.Nonempty
    · simpa [BoundaryHistory.erased, hc] using BDPrunes.tip a
    · simpa [BoundaryHistory.erased, hc] using BDPrunes.extinct (.leaf a)
  | speciation l r ihl ihr => exact BDPrunes.fork ihl ihr

theorem boundary_complete_erasure {α : Type*} [DecidableEq α] {s : GeneTree α} (h : BoundaryHistory s)
    (hc : h.Complete) : h.erased = BDTree.ofSpecies s := by
  induction h with
  | extinct s => exact False.elim hc
  | terminal a copies =>
    change copies.taxa.Nonempty at hc
    simp [BoundaryHistory.erased, BDTree.ofSpecies, hc]
  | speciation l r ihl ihr =>
    exact congrArg₂ BDTree.fork (ihl hc.1) (ihr hc.2)

/-- If every taxon is retained, the capped genealogy is a full witness even
though its within-edge history and terminal copy counts are unrestricted. Formal part of `lem:boundary`. -/
theorem boundary_complete_compression {s : GeneTree α} (h : BoundaryHistory s)
    (hc : h.Complete) : h.observed.cuts ∅ = (BDTree.ofSpecies s).cuts ∅ := by
  rw [boundary_compression_erasure h, boundary_complete_erasure h hc]

end FastMulRFS

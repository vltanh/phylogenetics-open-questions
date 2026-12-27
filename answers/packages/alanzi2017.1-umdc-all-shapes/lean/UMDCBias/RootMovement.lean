import UMDCBias.Defs

namespace UMDCBias
namespace Tree
variable {α : Type*} [DecidableEq α]

lemma tips_pos (t : Tree α) : 0 < t.tips := by
  induction t with
  | leaf a => simp [tips]
  | node l r il ir => simp only [tips]; omega

lemma taxa_nonempty (t : Tree α) : t.taxa.Nonempty := by
  induction t with
  | leaf a => simp [taxa]
  | node l r il ir => exact il.mono Finset.subset_union_left

lemma lineages_of_subset {t : Tree α} {C : Finset α} (h : t.taxa ⊆ C) :
    lineages C t = 1 := by
  cases t with
  | leaf a =>
      have ha : a ∈ C := h (by simp [taxa])
      simp [lineages, ha]
  | node l r =>
      change l.taxa ∪ r.taxa ⊆ C at h
      rw [lineages, if_pos h]

lemma lineages_le_tips (C : Finset α) (t : Tree α) : lineages C t ≤ t.tips := by
  induction t with
  | leaf a => simp [lineages, tips]; split_ifs <;> omega
  | node l r il ir =>
      simp only [lineages, tips]
      split_ifs
      · have := l.tips_pos; omega
      · omega

lemma not_subset_of_disjoint {t : Tree α} {C : Finset α}
    (h : Disjoint t.taxa C) : ¬t.taxa ⊆ C := by
  obtain ⟨a, ha⟩ := t.taxa_nonempty
  intro hs
  exact Finset.disjoint_left.mp h ha (hs ha)

lemma lineages_zero_of_disjoint {t : Tree α} {C : Finset α}
    (h : Disjoint t.taxa C) : lineages C t = 0 := by
  induction t with
  | leaf a =>
      have hn : a ∉ C := fun ha => Finset.disjoint_left.mp h (by simp [taxa]) ha
      simp [lineages, hn]
  | node l r il ir =>
      have hl := (Finset.disjoint_union_left.mp h).1
      have hr := (Finset.disjoint_union_left.mp h).2
      have hn := not_subset_of_disjoint h
      change ¬l.taxa ∪ r.taxa ⊆ C at hn
      rw [lineages, if_neg hn, il hl, ir hr, add_zero]

lemma lineages_node_le (C : Finset α) (l r : Tree α) :
    lineages C (.node l r) ≤ lineages C l + lineages C r := by
  by_cases h : l.taxa ∪ r.taxa ⊆ C
  · have hl := lineages_of_subset (Finset.subset_union_left.trans h)
    have hr := lineages_of_subset (Finset.subset_union_right.trans h)
    simp [lineages, h, hl, hr]
  · simp [lineages, h]

lemma lineages_node_disjoint_left {C : Finset α} {l : Tree α}
    (h : Disjoint l.taxa C) (r : Tree α) :
    lineages C (.node l r) = lineages C r := by
  have hn : ¬l.taxa ∪ r.taxa ⊆ C := fun hs =>
    not_subset_of_disjoint h (Finset.subset_union_left.trans hs)
  simp [lineages, hn, lineages_zero_of_disjoint h]

lemma lineages_node_comm (C : Finset α) (l r : Tree α) :
    lineages C (.node l r) = lineages C (.node r l) := by
  simp [lineages, Finset.union_comm, Nat.add_comm]

private theorem lineages_at_split (C : Finset α) (l r : Tree α)
    (h : ¬l.taxa ∪ r.taxa ⊆ C) :
    lineages C (.node l r) = lineages C l + lineages C r := by
  rw [lineages, if_neg h]

/-- The elementary rotation is a comparison of actual maximal-clade counts. -/
theorem root_rotation_nondecreasing (C : Finset α) (a b out : Tree α)
    (hout : ¬out.taxa ⊆ C) :
    lineages C (.node (.node a b) out) ≤
      lineages C (.node a (.node b out)) := by
  have h₁ : ¬(a.taxa ∪ b.taxa) ∪ out.taxa ⊆ C := fun h =>
    hout (Finset.subset_union_right.trans h)
  have h₂ : ¬b.taxa ∪ out.taxa ⊆ C := fun h =>
    hout (Finset.subset_union_right.trans h)
  have h₃ : ¬a.taxa ∪ (b.taxa ∪ out.taxa) ⊆ C := fun h =>
    h₂ (Finset.subset_union_right.trans h)
  rw [lineages_at_split C (.node a b) out h₁, lineages_at_split C a (.node b out) h₃,
    lineages_at_split C b out h₂]
  have h := lineages_node_le C a b
  omega

lemma self_mem_placements (t out : Tree α) : .node t out ∈ placements t out := by
  cases t <;> simp [placements]

lemma placements_taxa {t out r : Tree α} (hr : r ∈ placements t out) :
    r.taxa = t.taxa ∪ out.taxa := by
  induction t generalizing out r with
  | leaf a =>
      simp only [placements, Finset.mem_singleton] at hr
      subst r; rfl
  | node l u il iu =>
      simp only [placements, Finset.mem_insert, Finset.mem_union] at hr
      rcases hr with rfl | hl | hu
      · rfl
      · rw [il hl]
        simp only [taxa, Finset.union_assoc]
      · rw [iu hu]
        simp only [taxa]
        ac_rfl

/-- Moving a root down a pendant subtree cannot reduce a clade's lineage count
    when the other component contains at least one taxon outside that clade. -/
theorem placements_lineages_nondecreasing {C : Finset α} {t out r : Tree α}
    (hout : ¬out.taxa ⊆ C) (hr : r ∈ placements t out) :
    lineages C (.node t out) ≤ lineages C r := by
  induction t generalizing out r with
  | leaf a =>
      simp only [placements, Finset.mem_singleton] at hr
      subst r; exact le_rfl
  | node a b ia ib =>
      simp only [placements, Finset.mem_insert, Finset.mem_union] at hr
      rcases hr with rfl | ha | hb
      · exact le_rfl
      · have hn : ¬(.node b out : Tree α).taxa ⊆ C := fun h =>
          hout (Finset.subset_union_right.trans h)
        exact (root_rotation_nondecreasing C a b out hout).trans (ia hn ha)
      · have hn : ¬(.node a out : Tree α).taxa ⊆ C := fun h =>
          hout (Finset.subset_union_right.trans h)
        have hrot := root_rotation_nondecreasing C b a out hout
        have hswap : lineages C (.node (.node a b) out) =
            lineages C (.node (.node b a) out) := by
          simp [lineages, taxa, Finset.union_comm, Nat.add_comm]
        rw [hswap]
        exact hrot.trans (ib hn hb)

lemma placements_lineages_disjoint {C : Finset α} {t out r : Tree α}
    (ht : Disjoint t.taxa C) (hr : r ∈ placements t out) :
    lineages C r = lineages C out := by
  induction t generalizing out r with
  | leaf a =>
      simp only [placements, Finset.mem_singleton] at hr
      subst r; exact lineages_node_disjoint_left ht out
  | node a b ia ib =>
      have ha := (Finset.disjoint_union_left.mp ht).1
      have hb := (Finset.disjoint_union_left.mp ht).2
      simp only [placements, Finset.mem_insert, Finset.mem_union] at hr
      rcases hr with rfl | h | h
      · exact lineages_node_disjoint_left ht out
      · exact (ia ha h).trans (lineages_node_disjoint_left hb out)
      · exact (ib hb h).trans (lineages_node_disjoint_left ha out)

/-- Every species clade compatible with a common pendant block weakly prefers
    the block's attachment edge to any root inside the block. -/
theorem compatible_clade_attachment {C : Finset α} {t out r : Tree α}
    (disjoint : Disjoint t.taxa out.taxa)
    (compatible : Compatible t.taxa C) (hr : r ∈ placements t out) :
    lineages C (.node t out) ≤ lineages C r := by
  by_cases hout : out.taxa ⊆ C
  · rcases compatible with hAC | hCA | hd
    · have hall : t.taxa ∪ out.taxa ⊆ C := Finset.union_subset hAC hout
      have hroot : r.taxa ⊆ C := by rw [placements_taxa hr]; exact hall
      rw [lineages_of_subset hall, lineages_of_subset hroot]
    · obtain ⟨a, ha⟩ := out.taxa_nonempty
      exact False.elim (Finset.disjoint_left.mp disjoint (hCA (hout ha)) ha)
    · rw [lineages_node_disjoint_left hd out, placements_lineages_disjoint hd hr]
  · exact placements_lineages_nondecreasing hout hr

lemma taxa_mem_clades (s : Tree α) : s.taxa ∈ s.clades := by
  cases s <;> simp [taxa, clades]

lemma clade_subset {s : Tree α} {C : Finset α} (h : C ∈ s.clades) : C ⊆ s.taxa := by
  induction s with
  | leaf a =>
      simp only [clades, Finset.mem_singleton] at h
      subst C; exact Finset.Subset.refl _
  | node l r il ir =>
      simp only [clades, Finset.mem_insert, Finset.mem_union] at h
      rcases h with rfl | hl | hr
      · exact Finset.Subset.refl _
      · exact (il hl).trans Finset.subset_union_left
      · exact (ir hr).trans Finset.subset_union_right

lemma clades_compatible {s : Tree α} (hs : s.Valid)
    {A C : Finset α} (hA : A ∈ s.clades) (hC : C ∈ s.clades) : Compatible A C := by
  induction s with
  | leaf a =>
      simp only [clades, Finset.mem_singleton] at hA hC
      subst A; subst C; exact Or.inl (Finset.Subset.refl _)
  | node l r il ir =>
      simp only [clades, Finset.mem_insert, Finset.mem_union] at hA hC
      rcases hA with rfl | hAl | hAr
      · exact Or.inr (Or.inl (clade_subset (s := .node l r) (by simpa [clades] using hC)))
      · rcases hC with rfl | hCl | hCr
        · exact Or.inl ((clade_subset hAl).trans Finset.subset_union_left)
        · exact il hs.1 hAl hCl
        · exact Or.inr (Or.inr (hs.2.2.mono (clade_subset hAl) (clade_subset hCr)))
      · rcases hC with rfl | hCl | hCr
        · exact Or.inl ((clade_subset hAr).trans Finset.subset_union_right)
        · exact Or.inr (Or.inr (hs.2.2.symm.mono (clade_subset hAr) (clade_subset hCl)))
        · exact ir hs.2.1 hAr hCr

lemma dc_mono_of_lineages (s : Tree α) {g h : Tree α}
    (hle : ∀ C ∈ s.clades, lineages C g ≤ lineages C h) : dc g s ≤ dc h s := by
  induction s with
  | leaf a => exact le_rfl
  | node l r il ir =>
      have hl := il (fun C hC => hle C (by simp [clades, hC]))
      have hr := ir (fun C hC => hle C (by simp [clades, hC]))
      have hc := Nat.sub_le_sub_right (hle (l.taxa ∪ r.taxa) (by simp [clades])) 1
      simp only [dc]
      omega

/-- Raw UMDC root-clamping lemma, with no decomposition hypothesis. -/
theorem common_clade_root_clamp {s t out r : Tree α}
    (hs : s.Valid) (hclade : t.taxa ∈ s.clades)
    (hdisjoint : Disjoint t.taxa out.taxa) (hr : r ∈ placements t out) :
    dc (.node t out) s ≤ dc r s := by
  apply dc_mono_of_lineages s
  intro C hC
  exact compatible_clade_attachment hdisjoint (clades_compatible hs hclade hC) hr

end Tree
end UMDCBias

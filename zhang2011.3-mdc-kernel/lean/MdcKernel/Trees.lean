import MdcKernel.Defs

namespace MdcKernel
variable {α : Type*} [DecidableEq α]

 theorem leaves_nonempty (t : Tree α) : (leaves t).Nonempty := by
  induction t with
  | leaf a => exact ⟨a, by simp [leaves]⟩
  | node l r ihl ihr => exact ihl.mono Finset.subset_union_left

 theorem clade_subset (t : Tree α) {a : Finset α} (ha : a ∈ clades t) :
    a ⊆ leaves t := by
  induction t with
  | leaf x =>
      have he : a = {x} := by simpa [clades] using ha
      subst a; exact Finset.Subset.refl _
  | node l r ihl ihr =>
      simp only [clades, Finset.mem_insert, Finset.mem_union] at ha
      rcases ha with h | h | h
      · exact h ▸ Finset.Subset.refl _
      · exact (ihl h).trans Finset.subset_union_left
      · exact (ihr h).trans Finset.subset_union_right

 theorem clade_nonempty (t : Tree α) {a : Finset α} (ha : a ∈ clades t) :
    a.Nonempty := by
  induction t with
  | leaf x =>
      have he : a = {x} := by simpa [clades] using ha
      subst a; exact ⟨x, by simp⟩
  | node l r ihl ihr =>
      simp only [clades, Finset.mem_insert, Finset.mem_union] at ha
      rcases ha with h | h | h
      · subst a; exact (leaves_nonempty l).mono Finset.subset_union_left
      · exact ihl h
      · exact ihr h

 theorem root_mem_clades (t : Tree α) : leaves t ∈ clades t := by
  cases t <;> simp [leaves, clades]

 theorem disjoint_clades {l r : Tree α} (h : Disjoint (leaves l) (leaves r)) :
    Disjoint (clades l) (clades r) := by
  apply Finset.disjoint_left.mpr
  intro a hal har
  obtain ⟨x, hx⟩ := clade_nonempty l hal
  exact Finset.disjoint_left.mp h (clade_subset l hal hx) (clade_subset r har hx)

 theorem root_not_child_clades {l r : Tree α}
    (h : Disjoint (leaves l) (leaves r)) :
    leaves l ∪ leaves r ∉ clades l ∪ clades r := by
  intro ha
  rcases Finset.mem_union.mp ha with ha | ha
  · obtain ⟨x, hx⟩ := leaves_nonempty r
    exact Finset.disjoint_left.mp h
      (clade_subset l ha (Finset.mem_union_right _ hx)) hx
  · obtain ⟨x, hx⟩ := leaves_nonempty l
    exact Finset.disjoint_left.mp h hx
      (clade_subset r ha (Finset.mem_union_left _ hx))

 theorem clades_card (t : Tree α) (ht : Valid t) :
    (clades t).card + 1 = 2 * (leaves t).card := by
  induction t with
  | leaf a => simp [clades, leaves]
  | node l r ihl ihr =>
      obtain ⟨hl, hr, hd⟩ := ht
      have hcl := ihl hl
      have hcr := ihr hr
      rw [clades, Finset.card_insert_of_notMem (root_not_child_clades hd),
        Finset.card_union_of_disjoint (disjoint_clades hd), leaves,
        Finset.card_union_of_disjoint hd]
      omega

 theorem lineages_of_subset (t : Tree α) (a : Finset α)
    (h : leaves t ⊆ a) : lineages t a = 1 := by
  cases t with
  | leaf x =>
      have hx : x ∈ a := by simpa [leaves] using h
      simp [lineages, hx]
  | node l r => simp [lineages, h]

 theorem lineages_zero_iff (t : Tree α) (a : Finset α) :
    lineages t a = 0 ↔ Disjoint (leaves t) a := by
  induction t with
  | leaf x => simp [lineages, leaves]
  | node l r ihl ihr =>
      by_cases h : leaves l ∪ leaves r ⊆ a
      · have hn : ¬ Disjoint (leaves l ∪ leaves r) a := by
          obtain ⟨x, hx⟩ := (leaves_nonempty l).mono Finset.subset_union_left
          intro hd
          exact Finset.disjoint_left.mp hd hx (h hx)
        simp [lineages, leaves, h, hn]
      · simp [lineages, leaves, h, Nat.add_eq_zero, ihl, ihr, Finset.disjoint_union_left]

 theorem lineages_pos {t : Tree α} {a : Finset α}
    (ha : a.Nonempty) (hs : a ⊆ leaves t) : 1 ≤ lineages t a := by
  have hn : lineages t a ≠ 0 := by
    intro hz
    obtain ⟨x, hx⟩ := ha
    exact Finset.disjoint_left.mp ((lineages_zero_iff t a).mp hz) (hs hx) hx
  omega

 theorem lineages_one_clade (t : Tree α) (a : Finset α)
    (h : lineages t a = 1) : a ∩ leaves t ∈ clades t := by
  induction t with
  | leaf x =>
      have hx : x ∈ a := by simpa [lineages] using h
      simp [leaves, clades, hx]
  | node l r ihl ihr =>
      by_cases hs : leaves l ∪ leaves r ⊆ a
      · have he : a ∩ (leaves l ∪ leaves r) = leaves l ∪ leaves r :=
          Finset.inter_eq_right.mpr hs
        simp [leaves, clades, he]
      · have hadd : lineages l a + lineages r a = 1 := by
          simpa [lineages, hs] using h
        have hcases : (lineages l a = 1 ∧ lineages r a = 0) ∨
            (lineages l a = 0 ∧ lineages r a = 1) := by omega
        rcases hcases with ⟨hl, hr⟩ | ⟨hl, hr⟩
        · have hz : a ∩ leaves r = ∅ := by
            exact Finset.disjoint_iff_inter_eq_empty.mp
              (((lineages_zero_iff r a).mp hr).symm)
          have hm := ihl hl
          simpa [leaves, clades, Finset.inter_union_distrib_left, hz] using
            (Finset.mem_insert_of_mem (leaves l ∪ leaves r)
              (Finset.mem_union_left (clades r) hm))
        · have hz : a ∩ leaves l = ∅ := by
            exact Finset.disjoint_iff_inter_eq_empty.mp
              (((lineages_zero_iff l a).mp hl).symm)
          have hm := ihr hr
          simpa [leaves, clades, Finset.inter_union_distrib_left, hz] using
            (Finset.mem_insert_of_mem (leaves l ∪ leaves r)
              (Finset.mem_union_right (clades l) hm))

 theorem missing_clade_cost {g : Tree α} {a : Finset α}
    (ha : a.Nonempty) (hs : a ⊆ leaves g) (hm : a ∉ clades g) :
    1 ≤ extra g a := by
  have hp := lineages_pos ha hs
  have hn : lineages g a ≠ 1 := by
    intro h
    have hc := lineages_one_clade g a h
    rw [Finset.inter_eq_left.mpr hs] at hc
    exact hm hc
  unfold extra
  omega

 theorem missing_clades_le_dc (g s : Tree α) (h : leaves s = leaves g) :
    (clades s \ clades g).card ≤ dc g s := by
  classical
  have hsum : (clades s \ clades g).card ≤
      ∑ a ∈ clades s \ clades g, extra g a := by
    calc
      (clades s \ clades g).card = ∑ _a ∈ clades s \ clades g, 1 := by simp
      _ ≤ ∑ a ∈ clades s \ clades g, extra g a := by
        apply Finset.sum_le_sum
        intro a ha
        obtain ⟨has, hag⟩ := Finset.mem_sdiff.mp ha
        exact missing_clade_cost (clade_nonempty s has)
          (h ▸ clade_subset s has) hag
  unfold dc
  exact hsum.trans (Finset.sum_le_sum_of_subset_of_nonneg
    Finset.sdiff_subset (fun _ _ _ => Nat.zero_le _))

 theorem lineages_clade (g : Tree α) (hg : Valid g)
    {a : Finset α} (ha : a ∈ clades g) : lineages g a = 1 := by
  induction g with
  | leaf x =>
      have he : a = {x} := by simpa [clades] using ha
      subst a; simp [lineages]
  | node l r ihl ihr =>
      obtain ⟨hvl, hvr, hd⟩ := hg
      simp only [clades, Finset.mem_insert, Finset.mem_union] at ha
      rcases ha with hroot | hl | hr
      · subst a; simp [lineages]
      · have hzero : lineages r a = 0 := by
          apply (lineages_zero_iff r a).mpr
          apply Finset.disjoint_left.mpr
          intro x hxr hxa
          exact Finset.disjoint_left.mp hd (clade_subset l hl hxa) hxr
        by_cases hwhole : leaves l ∪ leaves r ⊆ a
        · simp [lineages, hwhole]
        · simp [lineages, hwhole, ihl hvl hl, hzero]
      · have hzero : lineages l a = 0 := by
          apply (lineages_zero_iff l a).mpr
          apply Finset.disjoint_left.mpr
          intro x hxl hxa
          exact Finset.disjoint_left.mp hd hxl (clade_subset r hr hxa)
        by_cases hwhole : leaves l ∪ leaves r ⊆ a
        · simp [lineages, hwhole]
        · simp [lineages, hwhole, ihr hvr hr, hzero]

 theorem dc_self (g : Tree α) (hg : Valid g) : dc g g = 0 := by
  apply Finset.sum_eq_zero
  intro a ha
  simp [extra, lineages_clade g hg ha]

 theorem dc_zero_iff_clades (g s : Tree α) (hg : Valid g)
    (hs : Valid s) (h : leaves s = leaves g) :
    dc g s = 0 ↔ clades s = clades g := by
  constructor
  · intro hz
    have hmiss := missing_clades_le_dc g s h
    rw [hz] at hmiss
    have hempty : clades s \ clades g = ∅ := Finset.card_eq_zero.mp (by omega)
    have hsub : clades s ⊆ clades g := Finset.sdiff_eq_empty_iff_subset.mp hempty
    have hcard : (clades s).card = (clades g).card := by
      have a := clades_card s hs
      have b := clades_card g hg
      rw [h] at a
      omega
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  · intro hc
    unfold dc
    rw [hc]
    exact dc_self g hg

end MdcKernel

module

public import RTDMosaic.Geometry

@[expose] public section

noncomputable section
open Finset

namespace RTDMosaic

variable {A : Type*} [DecidableEq A] {n r b : ℕ} {z y : ℕ → A}

theorem bracket (hs : LongRuns n r z) (h : (mismatches n z y).card < r)
    (b : ℕ) (hb : b ∈ switches n z) :
    ∃ i j, (i ∈ Ico (b-r) b ∧ j ∈ Ico b (b+r)) ∧ y i = z i ∧ y j = z j ∧
      Ioo i j ⊆ mismatches n z y := by
  obtain ⟨u,hu,v,hv,hu',hv'⟩ := sample_flanks hs hb
    (lt_of_le_of_lt (card_le_card (fun _ hh => (mem_inter.mp hh).2)) h)
  let L := (Ico (b-r) b).filter fun i => y i = z i
  let R := (Ico b (b+r)).filter fun i => y i = z i
  have hl : L.Nonempty := ⟨u,mem_filter.mpr ⟨hu,hu'⟩⟩
  have hr : R.Nonempty := ⟨v,mem_filter.mpr ⟨hv,hv'⟩⟩
  obtain ⟨hi,hi'⟩ := mem_filter.mp (L.max'_mem hl)
  obtain ⟨hj,hj'⟩ := mem_filter.mp (R.min'_mem hr)
  refine ⟨_,_,⟨hi,hj⟩,hi',hj',?_⟩
  intro x hx
  have := (hs.1 b hb).2
  rw [mem_Ico] at hi hj
  rw [mem_Ioo] at hx
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
  intro he
  by_cases hx' : x < b
  · exact not_le_of_gt hx.1 (L.le_max' x (mem_filter.mpr ⟨mem_Ico.mpr (by omega),he.symm⟩))
  · exact not_le_of_gt hx.2 (R.min'_le x (mem_filter.mpr ⟨mem_Ico.mpr (by omega),he.symm⟩))

theorem jump_in_bracket (hs : LongRuns n r z) (hb : b ∈ switches n z)
    {i j : ℕ} (hb' : i ∈ Ico (b-r) b ∧ j ∈ Ico b (b+r))
    (hi : y i = z i) (hj : y j = z j) : ∃ d ∈ switches n y, i < d ∧ d ≤ j := by
  obtain ⟨hu,hv⟩ := source_flanks hs hb hb'.1 hb'.2
  have hv' := (hs.1 b hb).2
  simp only [mem_Ico] at hb'
  by_contra! hn
  have he := constant_between n y i j (by omega) (by omega)
    (fun d hd h₁ h₂ => not_lt_of_ge h₂ (hn d hd h₁))
  exact ((mem_switches _ _ _).mp hb).2 ((hi.trans hu).symm.trans (he.trans (hj.trans hv)))

theorem bracket_labels (hs : LongRuns n r z) (hb : b ∈ switches n z)
    {i j d : ℕ} (hb' : i ∈ Ico (b-r) b ∧ j ∈ Ico b (b+r))
    (hi : y i = z i) (hj : y j = z j) (hd : i < d ∧ d ≤ j)
    (hu : ∀ a ∈ switches n y, i < a → a ≤ j → a = d) :
    y (d-1) = z (b-1) ∧ y d = z b := by
  obtain ⟨hl,hr⟩ := source_flanks hs hb hb'.1 hb'.2
  have hv := (hs.1 b hb).2
  simp only [mem_Ico] at hb'
  constructor
  · apply Eq.trans _ (hi.trans hl)
    symm
    apply constant_between n y _ _ (by omega) (by omega)
    intro a ha ha' ha''
    have := hu a ha ha' (by omega)
    omega
  · apply Eq.trans _ (hj.trans hr)
    apply constant_between n y _ _ hd.2 (by omega)
    intro a ha ha' ha''
    have := hu a ha (by omega) ha''
    omega

/-- `thm:matching` Matched flanking labels and total jump displacement follow from a short error set. -/
theorem locate (n r : ℕ) (z y : ℕ → A) (hs : LongRuns n r z)
    (h : (mismatches n z y).card < r) (hk : (switches n y).card ≤ (switches n z).card) :
    Aligned n z y (mismatches n z y).card := by
  classical
  choose! i j hb hi hj he using bracket hs h
  have sep : ∀ b ∈ switches n z, ∀ d ∈ switches n z, b < d → j b ≤ i d := by
    intro b hu d hv hlt
    have := hs.2 b hu d hv hlt
    have h₁ := mem_Ico.mp (hb b hu).1
    have h₂ := mem_Ico.mp (hb d hv).1
    by_contra hne
    have hx := he b hu (show i d ∈ Ioo (i b) (j b) from mem_Ioo.mpr (by omega))
    exact (mem_filter.mp hx).2 (hi d hv).symm
  have ex : ∀ b ∈ switches n z, ∃ d ∈ switches n y, i b < d ∧ d ≤ j b :=
    fun b hu => jump_in_bracket hs hu (hb b hu) (hi b hu) (hj b hu)
  choose! f hf hd using ex
  have hmono : StrictMonoOn f (↑(switches n z) : Set ℕ) := by
    intro b hu d hv hlt
    exact lt_of_le_of_lt ((hd b hu).2.trans (sep b hu d hv hlt)) (hd d hv).1
  have heq : (switches n z).image f = switches n y :=
    eq_of_subset_of_card_le (image_subset_iff.mpr hf) (by rw [card_image_of_injOn hmono.injOn];exact hk)
  refine ⟨f,hmono,heq,?_,?_⟩
  · intro b hu
    apply bracket_labels hs hu (hb b hu) (hi b hu) (hj b hu) (hd b hu)
    intro a ha ha' ha''
    rw [←heq] at ha
    obtain ⟨d,hv,rfl⟩ := mem_image.mp ha
    rcases lt_trichotomy b d with hlt|rfl|hgt
    · exact ((lt_of_le_of_lt (sep b hu d hv hlt) (hd d hv).1).not_ge ha'').elim
    · rfl
    · exact (ha'.not_ge ((hd d hv).2.trans (sep d hv b hu hgt))).elim
  · let g := fun b => Ioo (i b) (j b)
    have dis : (↑(switches n z) : Set ℕ).PairwiseDisjoint g := by
      intro b hu d hv hne
      apply disjoint_left.mpr
      intro a ha ha'
      have h₁ := mem_Ioo.mp ha
      have h₂ := mem_Ioo.mp ha'
      rcases lt_or_gt_of_ne hne with hlt|hlt
      · have := sep b hu d hv hlt
        omega
      · have := sep d hv b hu hlt
        omega
    have hcard : (∑ b ∈ switches n z, #(g b)) ≤ #(mismatches n z y) := by
      rw [←card_biUnion dis]
      exact card_le_card (biUnion_subset.mpr he)
    refine le_trans (sum_le_sum ?_) hcard
    intro b hu
    have h₁ := hb b hu
    have h₂ := hd b hu
    simp only [mem_Ico] at h₁
    rw [show g b = Ioo (i b) (j b) from rfl,Nat.card_Ioo]
    omega

end RTDMosaic

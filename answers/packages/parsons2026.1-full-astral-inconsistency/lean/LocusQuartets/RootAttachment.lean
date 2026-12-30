module

public import LocusQuartets.RootExternal

@[expose] public noncomputable section

namespace LocusQuartets.Root.Birth

open scoped Classical

/-- The outside species and the daughter meet at a speciation. -/
def Attached (S i : ℕ) (t : Tree) : Prop :=
  ∃ l r, Tree.join l r ∈ t.nodes ∧ spec (birth S) l.mask r.mask = true ∧
    ((4 ∈ lineages l.mask ∧ i ∈ lineages r.mask) ∨
     (4 ∈ lineages r.mask ∧ i ∈ lineages l.mask))

variable {a b i m S : ℕ} {l r t : Tree}

private theorem attached_fork :
    Attached S i (.join l r) ↔ Attached S i l ∨ Attached S i r ∨
      spec (birth S) l.mask r.mask = true ∧
        ((4 ∈ lineages l.mask ∧ i ∈ lineages r.mask) ∨
         (4 ∈ lineages r.mask ∧ i ∈ lineages l.mask)) := by
  simp only [Attached,Tree.nodes,Finset.mem_insert,Finset.mem_union,Tree.join.injEq]
  constructor
  · rintro ⟨x,y,⟨rfl,rfl⟩|h|h,hs,hu⟩
    · exact .inr (.inr ⟨hs,hu⟩)
    · exact .inl ⟨x,y,h,hs,hu⟩
    · exact .inr (.inl ⟨x,y,h,hs,hu⟩)
  · rintro (⟨x,y,h,hs,hu⟩|⟨x,y,h,hs,hu⟩|⟨hs,hu⟩)
    · exact ⟨x,y,.inr (.inl h),hs,hu⟩
    · exact ⟨x,y,.inr (.inr h),hs,hu⟩
    · exact ⟨l,r,.inl ⟨rfl,rfl⟩,hs,hu⟩

theorem external_zero (S : ℕ) (h : 4 ∉ lineages t.mask) : external S t = 0 := by
  cases t with
  | leaf => rfl
  | join l r =>
    rw [Tree.mask,lineages_union,Finset.mem_union,not_or] at h
    rw [external,ite_eq_right h.1,ite_eq_right h.2]

theorem daughter_colors (hx : 0 ∈ lineages S) (hy : 1 ∈ lineages S) :
    colors (birth S) 16 = 2 + (if 2 ∈ lineages S then 1 else 0) +
      (if 3 ∈ lineages S then 1 else 0) := by
  rw [mem_lineages] at hx hy
  simp only [colors,birth,carriers,hx,hy,ite_true,mem_lineages]
  cases S.testBit 2 <;> cases S.testBit 3 <;> decide +kernel

private theorem no_daughter_present (h : 4 ∉ lineages a) (S i : ℕ) :
    present a (carriers S i) = if i ∈ lineages a then 1 else 0 := by
  have he : a &&& carriers S i = 0 ↔ i ∉ lineages a := by
    rw [← bit_disjoint,carrier_set]
    split
    · rw [Finset.disjoint_insert_right,Finset.disjoint_singleton_right,and_iff_left h]
    · rw [Finset.disjoint_singleton_right]
  simp only [present,beq_iff_eq,he,ite_not]

private theorem sibling_colors (hi : lineages 15 \ lineages S = {i})
    (ha : 4 ∉ lineages a) (hs : Disjoint (lineages a) (lineages S)) :
    0 < colors (birth S) a ↔ i ∈ lineages a := by
  have h : 0 < colors (birth S) a ↔ ∃ k ∈ lineages a, k ∈ lineages 15 := by
    rw [show lineages 15 = {0,1,2,3} by decide +kernel]
    simp only [colors,birth,no_daughter_present ha,Finset.mem_insert,Finset.mem_singleton,
      and_or_left,exists_or,exists_eq_right]
    split_ifs <;> first | omega | tauto
  rw [h]
  constructor
  · rintro ⟨k,hk,hk'⟩
    have he : k ∈ lineages 15 \ lineages S :=
      Finset.mem_sdiff.mpr ⟨hk',Finset.disjoint_left.mp hs hk⟩
    rw [hi,Finset.mem_singleton] at he
    rwa [← he]
  · intro hk
    exact ⟨i,hk,(Finset.mem_sdiff.mp (show i ∈ lineages 15 \ lineages S by rw [hi]; simp)).1⟩

private theorem side_iff (hi : lineages 15 \ lineages S = {i})
    (hd : Disjoint (lineages a) (lineages b)) (ha : 4 ∈ lineages a) :
    0 < (if spec (birth S) a b then colors (birth S) b else 0) ↔
      spec (birth S) a b = true ∧ i ∈ lineages b := by
  split
  next hs =>
    rw [sibling_colors hi (Finset.disjoint_left.mp hd ha) (((spec_birth hd).mp hs).1 ha)]
    exact (and_iff_right hs).symm
  next h => simp [h]

theorem external_iff (hi : lineages 15 \ lineages S = {i}) (ht : t.On m) :
    0 < external S t ↔ Attached S i t := by
  induction ht with
  | leaf => simp [external,Attached,Tree.nodes]
  | @join n a b l r _ hd _ hl hr ihl ihr =>
    rw [← hl.mask_eq,← hr.mask_eq] at hd
    rw [attached_fork,← ihl,← ihr,external]
    by_cases ha : 4 ∈ lineages l.mask
    · have hb := Finset.disjoint_left.mp hd ha
      rw [ite_eq_left ha,Nat.add_pos_iff_pos_or_pos,side_iff hi hd ha,external_zero S hb]
      simp only [ha,hb,true_and,false_and,or_false,Nat.not_lt_zero,false_or]
    · rw [ite_eq_right ha,external_zero S ha]
      by_cases hb : 4 ∈ lineages r.mask
      · rw [ite_eq_left hb,Nat.add_pos_iff_pos_or_pos, spec_swap (birth S) r.mask l.mask,
          side_iff hi hd.symm hb]
        simp only [ha,hb,true_and,false_and,Nat.not_lt_zero,false_or]
      · simp only [ha,hb,ite_false,external_zero S hb,false_and,or_false,and_false,or_self]

theorem eligible_xy (hx : 0 ∈ lineages S) (hy : 1 ∈ lineages S)
    (hz : 2 ∉ lineages S) (hw : 3 ∉ lineages S) (t : Tree) : eligible S t = false := by
  rw [eligible,daughter_colors hx hy,ite_eq_right hz,ite_eq_right hw]
  simp

private theorem eligible_three (ht : t.On m) (hm : lineages 31 ⊆ lineages m)
    (hi : lineages 15 \ lineages S = {i}) (hc : colors (birth S) 16 = 3) :
    eligible S t = true ↔ Attached S i t := by
  have hd : 4 ∈ lineages t.mask := by rw [ht.mask_eq]; exact (slots hm).2.2.2.2
  have hb := (external_bound S ht hd).trans (colors_le _ _)
  rw [eligible,decide_eq_true_eq,← external_iff hi ht]
  omega

theorem eligible_xyz (ht : t.On m) (hm : lineages 31 ⊆ lineages m)
    (hx : 0 ∈ lineages S) (hy : 1 ∈ lineages S)
    (hz : 2 ∈ lineages S) (hw : 3 ∉ lineages S) :
    eligible S t = true ↔ Attached S 3 t := by
  apply eligible_three ht hm
  · ext i
    rw [show lineages 15 = {0,1,2,3} by decide +kernel]
    simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨rfl|rfl|rfl|rfl,h⟩ <;> first | rfl | contradiction
    · rintro rfl
      exact ⟨.inr (.inr (.inr rfl)),hw⟩
  · rw [daughter_colors hx hy,ite_eq_left hz,ite_eq_right hw]

theorem eligible_xyw (ht : t.On m) (hm : lineages 31 ⊆ lineages m)
    (hx : 0 ∈ lineages S) (hy : 1 ∈ lineages S)
    (hz : 2 ∉ lineages S) (hw : 3 ∈ lineages S) :
    eligible S t = true ↔ Attached S 2 t := by
  apply eligible_three ht hm
  · ext i
    rw [show lineages 15 = {0,1,2,3} by decide +kernel]
    simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨rfl|rfl|rfl|rfl,h⟩ <;> first | rfl | contradiction
    · rintro rfl
      exact ⟨.inr (.inr (.inl rfl)),hz⟩
  · rw [daughter_colors hx hy,ite_eq_right hz,ite_eq_left hw]

theorem eligible_xyzw (ht : t.On m) (hm : lineages 31 ⊆ lineages m)
    (hx : 0 ∈ lineages S) (hy : 1 ∈ lineages S)
    (hz : 2 ∈ lineages S) (hw : 3 ∈ lineages S) : eligible S t = true := by
  have hd : 4 ∈ lineages t.mask := by rw [ht.mask_eq]; exact (slots hm).2.2.2.2
  have hb := (external_bound S ht hd).trans (colors_le _ _)
  have hc : colors (birth S) 16 = 4 := by rw [daughter_colors hx hy,ite_eq_left hz,ite_eq_left hw]
  rw [eligible,decide_eq_true_eq]
  omega

end LocusQuartets.Root.Birth

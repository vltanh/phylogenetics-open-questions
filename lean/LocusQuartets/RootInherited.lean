module

public import LocusQuartets.RootBlocks

@[expose] public section

namespace LocusQuartets.Root.Birth

variable {a b i j m S : ℕ}

private theorem daughter_meet (hm : lineages 31 ⊆ lineages m) (hx : 0 ∈ lineages S) :
    ¬Disjoint (lineages (expandMask m S a)) (daughterLabels S) ↔ 4 ∈ lineages a := by
  rw [Finset.not_disjoint_iff]
  constructor
  · rintro ⟨x,hx,hx'⟩
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hx'
    exact (dau_mem.mp hx).1
  · intro h
    exact ⟨dau 0,dau_mem.mpr ⟨h,affected_iff.mpr ⟨by decide,(slots hm).1,hx⟩⟩,
      Finset.mem_image_of_mem _ hx⟩

private theorem maternal_meet (hb : 4 ∉ lineages b) :
    Disjoint (lineages (expandMask m S b)) (maternalLabels S) ↔
      Disjoint (lineages b) (lineages S) := by
  constructor
  · intro h
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    have hn : x ≠ 4 := fun he => hb (he ▸ hx)
    exact Finset.disjoint_left.mp h (mat_mem.mpr ⟨hx,hn⟩) (Finset.mem_image_of_mem _ hx')
  · intro h
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx'
    exact Finset.disjoint_left.mp h (mat_mem.mp hx).1 hk

private theorem paralog_iff (hm : lineages 31 ⊆ lineages m) (hx : 0 ∈ lineages S)
    (hd : Disjoint (lineages a) (lineages b)) :
    paralog S (expandMask m S a) (expandMask m S b) = false ↔
      (4 ∈ lineages a → Disjoint (lineages b) (lineages S)) := by
  simp only [paralog,decide_eq_false_iff_not,daughter_meet hm hx,not_and,not_not]
  exact imp_congr_right fun ha => maternal_meet (Finset.disjoint_left.mp hd ha)

/-- Every root merger has the same tag as in the genealogy expanded to
individual gene copies. -/
theorem expand_spec (hm : lineages 31 ⊆ lineages m) (hx : 0 ∈ lineages S)
    (hd : Disjoint (lineages a) (lineages b)) :
    spec (physical S) (expandMask m S a) (expandMask m S b) = spec (birth S) a b := by
  apply Bool.eq_iff_iff.mpr
  rw [spec_physical (expand_disjoint _ _ hd),paralog_iff hm hx hd,paralog_iff hm hx hd.symm,
    spec_birth hd]
  rfl

theorem carrier_set (S i : ℕ) :
    lineages (carriers S i) = if i ∈ lineages S then {i,4} else {i} := by
  ext j
  rw [mem_carriers]
  split
  next h => simp only [Finset.mem_insert,Finset.mem_singleton,h,and_true]
  next h => simp only [Finset.mem_singleton,h,and_false,or_false]

theorem card_singleton (A : Finset ℕ) (i : ℕ) :
    (A ∩ {i}).card = if i ∈ A then 1 else 0 := by
  split
  next h => rw [Finset.inter_singleton_of_mem h,Finset.card_singleton]
  next h => rw [Finset.inter_singleton_of_notMem h,Finset.card_empty]

theorem card_pair (A : Finset ℕ) (h : i ≠ j) :
    (A ∩ {i,j}).card = (if i ∈ A then 1 else 0) + (if j ∈ A then 1 else 0) := by
  by_cases hi : i ∈ A
  · rw [Finset.inter_insert_of_mem hi, Finset.card_insert_of_notMem (by simp [h]),
      card_singleton, ite_eq_left hi, Nat.add_comm]
  · rw [Finset.inter_insert_of_notMem hi, card_singleton,ite_eq_right hi,Nat.zero_add]

private theorem copies_expand (hm : i ∈ lineages m) (hi : i ≠ 4) (S a : ℕ) :
    size (expandMask m S a &&& lineages.symm (physicalCopies S i)) =
      size (a &&& carriers S i) := by
  rw [← lineages_card,← lineages_card,lineages_inter,lineages_inter,Equiv.apply_symm_apply,
    carrier_set,physicalCopies]
  split
  next h =>
    have ha : i ∈ affected m S := affected_iff.mpr ⟨hi,hm,h⟩
    simp only [card_pair _ (mat_ne_dau i i),card_pair _ hi,mat_mem,dau_mem,ha,and_iff_left hi,and_true]
  next =>
    simp only [card_singleton,mat_mem,and_iff_left hi]

private theorem present_eq {i j : ℕ} (h : size (a &&& i) = size (b &&& j)) :
    present a i = present b j := by
  have hz (m : ℕ) : m = 0 ↔ size m = 0 := by
    rw [← lineages_card, Finset.card_eq_zero, ← lineages_zero, lineages.injective.eq_iff]
  simp only [present, beq_iff_eq, hz (a &&& i), hz (b &&& j), h]

theorem expand_colors (hm : lineages 31 ⊆ lineages m) (S a : ℕ) :
    colors (physical S) (expandMask m S a) = colors (birth S) a := by
  obtain ⟨h₀,h₁,h₂,h₃,_⟩ := slots hm
  simp only [colors,physical,birth,present_eq (copies_expand h₀ (by decide) _ _),
    present_eq (copies_expand h₁ (by decide) _ _),present_eq (copies_expand h₂ (by decide) _ _),
    present_eq (copies_expand h₃ (by decide) _ _)]

theorem expand_choices (hm : lineages 31 ⊆ lineages m) (S a : ℕ) :
    choices (physical S) (expandMask m S a) = choices (birth S) a := by
  obtain ⟨h₀,h₁,h₂,h₃,_⟩ := slots hm
  simp only [choices,physical,birth,copies_expand h₀ (by decide),copies_expand h₁ (by decide),
    copies_expand h₂ (by decide),copies_expand h₃ (by decide)]

theorem expand_pairing (hm : lineages 31 ⊆ lineages m) (S a : ℕ) :
    pairing (physical S) (expandMask m S a) = pairing (birth S) a := by
  obtain ⟨h₀,h₁,h₂,_,_⟩ := slots hm
  simp only [pairing,physical,birth,present_eq (copies_expand h₀ (by decide) _ _),
    present_eq (copies_expand h₁ (by decide) _ _),present_eq (copies_expand h₂ (by decide) _ _)]
  rfl

theorem expand_accepts (hm : lineages 31 ⊆ lineages m) (S : ℕ) (s : Split) (a b e : ℕ) :
    accepts (physical S) s (expandMask m S a) (expandMask m S b) e =
      accepts (birth S) s a b e := by
  simp only [accepts,expand_colors hm,expand_pairing hm]

end LocusQuartets.Root.Birth

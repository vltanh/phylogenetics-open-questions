module

public import LocusQuartets.RootBirth

@[expose] public noncomputable section

namespace LocusQuartets.Root

namespace Birth

open scoped Classical
open Kingman

variable {m b S : ℕ} {t : Tree}

private theorem exists_tree (hm : 0 < m) : ∃ t : Tree, t.On m := by
  have h : histories (size m - 1) m ≠ [] := by
    intro he
    have := count_pos hm
    simp [count,he] at this
  obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil _ h
  exact ⟨q.2,shape_on (List.mem_map_of_mem (f := Prod.snd) hq)⟩

theorem completions_pos (ht : t.On m) : 0 < completions (initial m) t := by
  rw [completions,ite_eq_left ht.initial_subset,ways_initial (fun _ hi => ht.initial_mem hi)]
  clear ht
  induction t with
  | leaf => exact Fintype.card_unit.symm ▸ Nat.zero_lt_one
  | join l r hl hr =>
    rw [Tree.card_ranking]
    exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.mul_pos hl hr)

/-- First the z and w mothers merge, then the daughter joins their clade. -/
private def trio : Tree := .join (.join (.leaf 4) (.leaf 8)) (.leaf 16)

private theorem trio_on : trio.On 28 := by
  have hl : (Tree.leaf 4).On 4 := .leaf _ (by decide +kernel)
  have hr : (Tree.leaf 8).On 8 := .leaf _ (by decide +kernel)
  have h : (Tree.join (.leaf 4) (.leaf 8)).On 12 :=
    .join (by decide) (by rw [bit_disjoint]; decide)
      (by rw [← lineages_union]; rfl) hl hr
  exact .join (by decide) (by rw [bit_disjoint]; decide) (by rw [← lineages_union]; rfl)
    h (.leaf 16 (by decide +kernel))

private theorem trio_pos (hx : 0 ∈ lineages S) (hy : 1 ∈ lineages S)
    (hz : 2 ∉ lineages S) (hw : 3 ∉ lineages S) (agg : Bool) :
    0 < score (birth S) agg .xy trio 0 1 := by
  have hs : spec (birth S) 12 16 = true := by
    rw [spec_birth (by rw [bit_disjoint]; decide)]
    refine ⟨fun h => ((by decide +kernel : 4 ∉ lineages 12) h).elim, fun _ => ?_⟩
    rw [show lineages 12 = {2,3} by decide +kernel, Finset.disjoint_insert_left,
      Finset.disjoint_singleton_left]
    exact ⟨hz,hw⟩
  have ha : accepts (birth S) .xy 12 16 0 = true := by
    rw [mem_lineages] at hx hy hz hw
    simp only [accepts,colors,pairing,birth,carriers,hx,hy,hz,hw,ite_true]
    decide +kernel
  rw [trio,score,show (Tree.join (.leaf 4) (.leaf 8)).mask = 12 from rfl,
    show (Tree.leaf 16).mask = 16 from rfl]
  simp only [hs,ite_true,ha]
  have : 0 < 1 * choices (birth S) 12 * choices (birth S) 16 :=
    Nat.mul_pos (Nat.mul_pos Nat.zero_lt_one (choices_pos _ _)) (choices_pos _ _)
  split <;> omega

private theorem maternal_incomplete (hd : Disjoint (lineages 28) (lineages b)) (S : ℕ) :
    colors (maternal S) b < 4 := by
  have hz : b &&& 4 = 0 := (bit_disjoint _ _).mp (hd.symm.mono_right (by decide +kernel))
  have hp : present b 4 = 0 := by simp [present,hz]
  have h (k : ℕ) : present b k ≤ 1 := by unfold present; split <;> omega
  simp only [colors,maternal,hp]
  have := h 1
  have := h 2
  have := h 8
  omega

private theorem root_dup (hx : 0 ∈ lineages S) (hd : Disjoint (lineages 28) (lineages b))
    (hb : 0 ∈ lineages b) : spec (birth S) 28 b = false ∧ spec (maternal S) 28 b = false := by
  have h : ¬Clear S 28 b := fun h =>
    Finset.disjoint_left.mp (h.1 (by decide +kernel)) hb hx
  exact ⟨Bool.eq_false_iff.mpr (mt (spec_birth hd).mp h),
    Bool.eq_false_iff.mpr (mt (spec_maternal hd).mp h)⟩

private theorem ordered_score (p : Pattern) (agg : Bool) (s : Split) (l r : Tree) :
    score p agg s (orderedJoin l r) 0 1 = score p agg s (.join l r) 0 1 := by
  rw [orderedJoin]
  split
  · rfl
  · exact score_swap _ _ _ _ _ _ _

private theorem maternal_none (hx : 0 ∈ lineages S)
    (hd : Disjoint (lineages 28) (lineages t.mask)) (hb : 0 ∈ lineages t.mask)
    (agg : Bool) (s : Split) : score (maternal S) agg s (orderedJoin trio t) 0 1 = 0 := by
  rw [ordered_score,score,trio_on.mask_eq]
  simp only [(root_dup hx hd hb).2,Bool.false_eq_true,ite_false]
  have hn : colors (maternal S) trio.mask < 4 := by
    rw [trio_on.mask_eq]
    simp only [maternal, colors]
    decide +kernel
  rw [score_incomplete _ _ _ _ _ _ hn,score_incomplete _ _ _ _ _ _ (maternal_incomplete hd S)]

theorem strict_tree (hm : lineages 31 ⊆ lineages m)
    (hx : 0 ∈ lineages S) (hy : 1 ∈ lineages S) (hz : 2 ∉ lineages S) (hw : 3 ∉ lineages S)
    (agg : Bool) {s : Split} (hne : s ≠ .xy) :
    ∃ z : Tree, z.On m ∧
      (if admits s z then maternalGap S agg s z else 0) < outcome (birth S) agg .xy s id z := by
  let b := lineages.symm (lineages m \ lineages 28)
  have hb : lineages b = lineages m \ lineages 28 := lineages.apply_symm_apply _
  have h₀ : 0 ∈ lineages b := by
    rw [hb]
    exact Finset.mem_sdiff.mpr ⟨(slots hm).1,by decide +kernel⟩
  obtain ⟨z,ht⟩ := exists_tree ((lineages_nonempty _).mp ⟨_,h₀⟩)
  have hd : Disjoint (lineages 28) (lineages b) := by rw [hb]; exact Finset.disjoint_sdiff
  have hv : lineages 28 ∪ lineages b = lineages m := by
    rw [hb]
    exact Finset.union_sdiff_of_subset (Finset.Subset.trans (by decide +kernel) hm)
  have h₁ : 28 ≠ b := by
    rintro he
    exact (by decide +kernel : 0 ∉ lineages 28) (he ▸ h₀)
  have ht' : (orderedJoin trio z).On m := by
    rw [orderedJoin,trio_on.mask_eq,ht.mask_eq]
    split
    next h => exact .join h hd hv trio_on ht
    next h => exact .join (by omega) hd.symm ((Finset.union_comm _ _).trans hv) ht trio_on
  refine ⟨_,ht',?_⟩
  rw [← ht.mask_eq] at hd h₀
  have hn := maternal_none hx hd h₀ agg
  rw [maternalGap,hn,hn,sub_self,ite_self,outcome,id_eq,
    maternal_eq hm ht' hx hy (.inl hne) agg,hn,Nat.cast_zero,sub_zero,Nat.cast_pos,
    ordered_score,score,trio_on.mask_eq]
  simp only [(root_dup hx hd h₀).1,Bool.false_eq_true,ite_false]
  exact Nat.add_pos_left (trio_pos hx hy hz hw agg) _

theorem gap_sum_pos (hm : lineages 31 ⊆ lineages m)
    (hx : 0 ∈ lineages S) (hy : 1 ∈ lineages S) (hz : 2 ∉ lineages S) (hw : 3 ∉ lineages S)
    (agg : Bool) {s : Split} (hne : s ≠ .xy) :
    0 < weighted m (initial m) (outcome (birth S) agg .xy s id) := by
  rw [← maternal_cancel hm S agg s,weighted,weighted]
  apply Finset.sum_lt_sum
  · intro z h
    exact mul_le_mul_of_nonneg_left (gap_lower hm hx hy (shapes_iff.mp (List.mem_toFinset.mp h))
      agg s) (Nat.cast_nonneg _)
  · obtain ⟨z,ht,hz⟩ := strict_tree hm hx hy hz hw agg hne
    exact ⟨z,List.mem_toFinset.mpr (shapes_iff.mpr ht),
      mul_lt_mul_of_pos_left hz (Nat.cast_pos.mpr (completions_pos ht))⟩

end Birth

/-- A birth above exactly two of the focal species gives a strictly
positive contrast against either rival, for every number of mothers. -/
theorem birth_pos {m S : ℕ} (hm : lineages 31 ⊆ lineages m)
    (hx : 0 ∈ lineages S) (hy : 1 ∈ lineages S) (hz : 2 ∉ lineages S) (hw : 3 ∉ lineages S)
    (agg : Bool) {s : Split} (hne : s ≠ .xy) :
    0 < rootTest (birth S) m agg .xy s id := by
  rw [rootTest_pairEval _ _ _ _ _ _ (Birth.positive hm),pairEval_initial _ _ (Birth.positive hm),
    ← weighted_initial]
  exact div_pos (Birth.gap_sum_pos hm hx hy hz hw agg hne)
    (Nat.cast_pos.mpr (count_pos (Birth.positive hm)))

theorem birth_pos_iff {m S : ℕ} (hm : lineages 31 ⊆ lineages m)
    (hx : 0 ∈ lineages S) (hy : 1 ∈ lineages S) (agg : Bool) {s : Split} (hne : s ≠ .xy) :
    0 < rootTest (birth S) m agg .xy s id ↔ 2 ∉ lineages S ∧ 3 ∉ lineages S := by
  constructor
  · intro h
    refine not_or.mp ?_
    intro he
    rw [birth_zero hm hx hy he] at h
    exact lt_irrefl _ h
  · exact fun h => birth_pos hm hx hy h.1 h.2 agg hne

end LocusQuartets.Root

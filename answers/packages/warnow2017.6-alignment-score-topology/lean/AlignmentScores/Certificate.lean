module
public import AlignmentScores.Signal

@[expose] public noncomputable section
open AlignmentScores Finset
namespace AlignmentScoresProof
attribute [local instance] Classical.propDecidable

section
variable {n r : ℕ}

private def encodes (f : Column n r) (C : Finset (Fin n)) :=
  ∃ a b : Fin r, a ≠ b ∧ ∀ i : Fin n, f i = some (if i ∈ C then a else b)

private lemma by_anchor (f : Column n r) (C : Finset (Fin n)) (x : Fin n)
    (mem : x ∈ C) (h : encodes f C) : C = univ.filter (fun i => f i = f x) := by
  obtain ⟨a,b,diff,eq⟩ := h
  ext i
  by_cases hi : i ∈ C <;> simp [eq,mem,hi,diff.symm]

private lemma cost_excess (u : Tree n) (hu : u.valid) (anchor : Fin n)
    (S : Finset (Finset (Fin n)))
    (ok : ∀ C ∈ S, anchor ∈ C ∧ 2 ≤ C.card ∧ C.card ≤ n - 2 ∧ ¬ displays u C)
    (f : Column n r) :
    (S.filter (fun C => encodes f C)).card + observedLower f ≤ siteParsimony u f := by
  by_cases mem : (S.filter (fun C => encodes f C)).Nonempty
  · obtain ⟨C,hc⟩ := mem
    obtain ⟨c,h⟩ := mem_filter.mp hc
    obtain ⟨x,lo,hi,miss⟩ := ok C c
    have size : (S.filter (fun C => encodes f C)).card ≤ 1 := by
      apply card_le_one.mpr
      intro A ha B hb
      obtain ⟨ca,ea⟩ := mem_filter.mp ha
      obtain ⟨cb,eb⟩ := mem_filter.mp hb
      exact (by_anchor f A anchor (ok A ca).1 ea).trans (by_anchor f B anchor (ok B cb).1 eb).symm
    obtain ⟨a,b,diff,eq⟩ := h
    have proper : ∃ i, i ∉ C := by
      by_contra! all
      have e : C = univ := eq_univ_of_forall all
      rw [e,card_univ,Fintype.card_fin] at hi lo
      omega
    have lower := binary_miss f u hu (by omega) C ⟨anchor,x⟩ proper a b diff eq miss
    have small : univ.filter (fun y => ∃ i, f i = some y) ⊆ ({a,b} : Finset (Fin r)) := by
      intro y hy
      obtain ⟨i,hi⟩ := (mem_filter.mp hy).2
      rw [eq,Option.some.injEq] at hi
      split at hi <;> simp [← hi]
    have bound := card_le_card small
    rw [card_pair diff] at bound
    unfold observedLower
    omega
  · rw [not_nonempty_iff_eq_empty.mp mem,card_empty,zero_add]
    exact observed_cost f u hu

private lemma support_add (c : Column n r) (columns : List (Column n r)) (C : Finset (Fin n)) :
    supportCount (c::columns) C = (if encodes c C then 1 else 0) + supportCount columns C := by
  by_cases h : encodes c C
  · unfold encodes at h
    simp [supportCount,encodes,h,Nat.add_comm]
  · unfold encodes at h
    simp [supportCount,encodes,h]
end

theorem support_lower {n r : ℕ} (u : Tree n) (hu : u.valid) (anchor : Fin n)
    (columns : List (Column n r)) (S : Finset (Finset (Fin n)))
    (ok : ∀ C ∈ S, anchor ∈ C ∧ 2 ≤ C.card ∧ C.card ≤ n - 2 ∧ ¬ displays u C) :
    (∑ C ∈ S, supportCount columns C) + (columns.map observedLower).sum ≤
      alignmentParsimony u columns := by
  induction columns with
  | nil => simp [supportCount,alignmentParsimony]
  | cons c cs ih =>
    have lower := cost_excess u hu anchor S ok c
    simp only [support_add,sum_add_distrib,sum_boole,Nat.cast_id,List.map_cons,List.sum_cons,
      alignmentParsimony] at ih ⊢
    omega

theorem split_error_bound {n r : ℕ} (t u : Tree n) (_ht : t.valid) (hu : u.valid)
    (anchor : Fin n) (columns : List (Column n r)) (z : ℕ)
    (h : alignmentParsimony u columns ≤ alignmentParsimony t columns + z) :
    (∑ s ∈ (referenceSplits t anchor).filter (fun side => ¬ displays u side),
      supportCount columns s) ≤
      alignmentParsimony t columns - (columns.map observedLower).sum + z := by
  let S := (referenceSplits t anchor).filter (fun side => ¬ displays u side)
  have ok (C) (hc : C ∈ S) : anchor ∈ C ∧ 2 ≤ C.card ∧ C.card ≤ n - 2 ∧ ¬ displays u C := by
    obtain ⟨c,miss⟩ := mem_filter.mp hc
    obtain ⟨_,x,lo,hi⟩ := mem_filter.mp c
    exact ⟨x,lo,hi,miss⟩
  have bound := support_lower u hu anchor columns S ok
  change (∑ s ∈ S, supportCount columns s) ≤ _
  omega

theorem missed_count {n r : ℕ} (t u : Tree n) (ht : t.valid) (hu : u.valid)
    (anchor : Fin n) (columns : List (Column n r)) (z w : ℕ)
    (h : alignmentParsimony u columns ≤ alignmentParsimony t columns + z)
    (weights : ∀ s ∈ referenceSplits t anchor, w ≤ supportCount columns s) :
    ((referenceSplits t anchor).filter (fun side => ¬ displays u side)).card * w ≤
      alignmentParsimony t columns - (columns.map observedLower).sum + z := by
  apply le_trans _ (split_error_bound t u ht hu anchor columns z h)
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum (fun s hs => weights s (mem_filter.mp hs).1)

private lemma large_side {n : ℕ} (hn : 2 ≤ n) (u : Tree n) (hu : u.valid)
    (C : Finset (Fin n)) (ne : C.Nonempty) (miss : ¬ displays u C) : 2 ≤ C.card := by
  by_contra! small
  obtain ⟨i,rfl⟩ := card_eq_one.mp (show C.card = 1 by have := card_pos.mpr ne; omega)
  rcases singleton_edge u i (hu.2 i) with h|h
  · have := valid_length hu
    rw [h,List.length_singleton] at this
    omega
  exact miss (.inl h)

theorem missed_internal {n : ℕ} (t u : Tree n) (ht : t.valid) (hu : u.valid)
    (hn : 2 ≤ n) (anchor : Fin n) (diff : ¬ sameTopology t u) :
    ∃ C ∈ referenceSplits t anchor, ¬ displays u C := by
  obtain ⟨C,hc,miss⟩ := missing_edge t u ht hu hn diff
  obtain ⟨i,_,hi⟩ := edge_proper t ht.1 _ hc
  have rev : ¬ displays u (univ \ C) := by
    rintro (h|h)
    · exact miss (.inr h)
    exact miss (.inl (by simpa using h))
  have a := large_side hn u hu C (edge_inside _ _ hc).1 miss
  have b := large_side hn u hu _ ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩⟩ rev
  have eq : (univ \ C).card = n - C.card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  by_cases ha : anchor ∈ C
  · exact ⟨C,mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_append_left _ hc),
      ha,a,by omega⟩,miss⟩
  exact ⟨_,mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_append_right _
    (List.mem_map.mpr ⟨_,hc,rfl⟩)),mem_sdiff.mpr ⟨mem_univ _,ha⟩,b,by omega⟩,rev⟩

theorem certified_topology {n r : ℕ} (t u : Tree n) (ht : t.valid) (hu : u.valid)
    (hn : 2 ≤ n) (anchor : Fin n) (columns : List (Column n r)) (z : ℕ)
    (h : alignmentParsimony u columns ≤ alignmentParsimony t columns + z)
    (margin : ∀ C ∈ referenceSplits t anchor,
      alignmentParsimony t columns - (columns.map observedLower).sum + z < supportCount columns C) :
    sameTopology t u := by
  by_contra diff
  obtain ⟨C,hc,miss⟩ := missed_internal t u ht hu hn anchor diff
  have upper := split_error_bound t u ht hu anchor columns z h
  have lower := single_le_sum (f:=supportCount columns) (fun _ _ => Nat.zero_le _)
    (show C ∈ (referenceSplits t anchor).filter (fun side => ¬ displays u side)
      from mem_filter.mpr ⟨hc,miss⟩)
  exact (margin C hc).not_ge (lower.trans upper)

end AlignmentScoresProof

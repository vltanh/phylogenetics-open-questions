module

public import Bicomb.Geometry

@[expose] public noncomputable section

namespace Bicomb

open scoped Classical BigOperators

private theorem toFinset_filter_labels (xs : List ℕ) (S : Labels) :
    (xs.filter fun i => decide (i ∈ S)).toFinset = xs.toFinset ∩ S := by
  ext i
  simp

private theorem take_filter_lift (xs : List ℕ) (keep : ℕ → Bool) (k : ℕ) :
    ∃ j ≤ xs.length, (xs.take j).filter keep = (xs.filter keep).take k := by
  induction xs generalizing k with
  | nil => exact ⟨0, by simp⟩
  | cons a xs ih =>
    cases k with
    | zero => exact ⟨0, by simp⟩
    | succ k =>
      by_cases h : keep a = true
      · obtain ⟨j, hj, he⟩ := ih k
        exact ⟨j + 1, by simpa using hj, by simp [h, he]⟩
      · obtain ⟨j, hj, he⟩ := ih (k + 1)
        exact ⟨j + 1, by simpa using hj, by simp [h, he]⟩

private theorem toFinset_take_one (xs : List ℕ) (h : 1 ≤ xs.length) :
    ∃ i ∈ xs, (xs.take 1).toFinset = {i} := by
  cases xs with
  | nil => simp at h
  | cons i xs => exact ⟨i, by simp, by simp⟩

private theorem comb_prefix_iff (xs : List ℕ) (C : Labels) :
    C ∈ comb xs ↔ (∃ i ∈ xs, ({i} : Labels) = C) ∨
      (∃ l : List ℕ, l <+: xs ∧ l ≠ [] ∧ l.toFinset = C) := by
  simp only [comb, Finset.mem_union, Finset.mem_image, List.mem_toFinset, Finset.mem_Icc]
  constructor
  · rintro (h | ⟨k, ⟨hlo, hhi⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨xs.take k, List.take_prefix k xs, by
        intro h
        have hl := congrArg List.length h
        simp [min_eq_left hhi] at hl
        omega, rfl⟩
  · rintro (h | ⟨l, hp, hn, rfl⟩)
    · exact Or.inl h
    · have hl := hp.length_le
      by_cases h : 2 ≤ l.length
      · exact Or.inr ⟨l.length, ⟨h, hl⟩, congrArg List.toFinset (List.prefix_iff_eq_take.mp hp).symm⟩
      · have hlen : l.length = 1 := by cases l <;> simp_all
        have ht : l = xs.take 1 := by simpa [hlen] using List.prefix_iff_eq_take.mp hp
        obtain ⟨i, hi, hsingle⟩ := toFinset_take_one xs (by omega)
        exact Or.inl ⟨i, hi, hsingle.symm.trans (congrArg List.toFinset ht.symm)⟩

theorem restrict_comb (xs : List ℕ) (S : Labels) :
    restrictTree (comb xs) S = comb (xs.filter fun i => decide (i ∈ S)) := by
  let keep : ℕ → Bool := fun i => decide (i ∈ S)
  ext C
  change C ∈ restrictTree (comb xs) S ↔ C ∈ comb (xs.filter keep)
  rw [restrictTree, Finset.mem_filter, Finset.mem_image, comb_prefix_iff]
  constructor
  · rintro ⟨⟨U, hu, rfl⟩, hU⟩
    rw [comb_prefix_iff] at hu
    rcases hu with ⟨i, hi, rfl⟩ | ⟨l, hp, _, rfl⟩
    · obtain ⟨j, hj⟩ := hU
      have heq : j = i := by simpa using (Finset.mem_inter.mp hj).1
      subst j
      have hiS := (Finset.mem_inter.mp hj).2
      exact Or.inl ⟨i, List.mem_filter.mpr ⟨hi, by simp [keep, hiS]⟩,
        by ext j; by_cases h : j = i <;> simp [h, hiS]⟩
    · refine Or.inr ⟨l.filter keep, hp.filter keep, ?_, toFinset_filter_labels l S⟩
      intro hempty
      rw [← toFinset_filter_labels l S, show l.filter keep = [] from hempty] at hU
      simp at hU
  · rintro (⟨i, hi, rfl⟩ | ⟨l, hp, hn, rfl⟩)
    · obtain ⟨hi, hS⟩ := List.mem_filter.mp hi
      have hiS : i ∈ S := by simpa [keep] using hS
      exact ⟨⟨{i}, (comb_prefix_iff xs _).mpr (Or.inl ⟨i, hi, rfl⟩),
        by ext j; by_cases h : j = i <;> simp [h, hiS]⟩, by simp⟩
    · obtain ⟨j, _, he⟩ := take_filter_lift xs keep l.length
      have hf : (xs.take j).filter keep = l := he.trans (List.prefix_iff_eq_take.mp hp).symm
      have hprefix : xs.take j ≠ [] := by
        intro hempty
        rw [hempty, List.filter_nil] at hf
        exact hn hf.symm
      refine ⟨⟨(xs.take j).toFinset, (comb_prefix_iff xs _).mpr
        (Or.inr ⟨xs.take j, List.take_prefix j xs, hprefix, rfl⟩), ?_⟩, ?_⟩
      · rw [← toFinset_filter_labels, show (xs.take j).filter _ = l from hf]
      · exact Finset.ne_empty_iff_nonempty.mp (by simpa using hn)

theorem restrict_markedWord (left right : List ℕ) (S : Labels)
    (hS : ((left.toFinset ∪ right.toFinset) ∩ S).Nonempty) :
    restrictTree (tree (markedWord left right)) S =
      tree (markedWord (left.filter fun i => decide (i ∈ S))
        (right.filter fun i => decide (i ∈ S))) := by
  simp only [tree_markedWord, arms, fork, toFinset_filter_labels]
  rw [show (left.toFinset ∩ S) ∪ (right.toFinset ∩ S) =
    (left.toFinset ∪ right.toFinset) ∩ S by ext i; simp [or_and_right]]
  have hrestrict (A B : Hierarchy) (U : Labels) (hU : (U ∩ S).Nonempty) :
      restrictTree (insert U (A ∪ B)) S =
        insert (U ∩ S) (restrictTree A S ∪ restrictTree B S) := by
    ext C
    simp only [restrictTree, Finset.image_insert, Finset.image_union, Finset.mem_filter,
      Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨h | h | h, hC⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h, hC⟩)
      · exact Or.inr (Or.inr ⟨h, hC⟩)
    · rintro (rfl | ⟨h, hC⟩ | ⟨h, hC⟩)
      · exact ⟨Or.inl rfl, hU⟩
      · exact ⟨Or.inr (Or.inl h), hC⟩
      · exact ⟨Or.inr (Or.inr h), hC⟩
  rw [hrestrict _ _ _ hS, restrict_comb, restrict_comb]

theorem erase_markedWord (left right : List ℕ) (S : Labels) :
    eraseTo (markedWord left right) S =
      markedWord (left.filter fun i => decide (i ∈ S))
        (right.filter fun i => decide (i ∈ S)) := by
  simp [eraseTo, markedWord, List.filter_map, Function.comp_def, List.filter_reverse]

end Bicomb

import SegmentSkeletons.Model

namespace SegmentSkeletons

open Finset
open scoped BigOperators

private theorem opposite_orders_repeat {n : ℕ} (u v : Segment n) (ne : u ≠ v) (w : List (Segment n))
    (forward : [u,v].Sublist w) (backward : [v,u].Sublist w) :
    2 ≤ w.count u ∨ 2 ≤ w.count v := by
  classical
  by_contra! once
  let keep := fun a : Segment n => decide (a = u ∨ a = v)
  let restricted := w.filter keep
  have fwd : [u,v].Sublist restricted := by simpa [keep,restricted] using forward.filter keep
  have back : [v,u].Sublist restricted := by simpa [keep,restricted] using backward.filter keep
  have nodup : restricted.Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro a
    by_cases allowed : a = u ∨ a = v
    · have yes : keep a = true := decide_eq_true allowed
      unfold restricted
      rw [List.count_filter yes]
      rcases allowed with rfl | rfl <;> omega
    · have no : a ∉ restricted := by simp [restricted, keep, allowed]
      simp [List.count_eq_zero_of_not_mem no]
  have scope : restricted.toFinset ⊆ {u,v} := by
    intro a present
    have contains : a ∈ restricted := List.mem_toFinset.mp present
    have allowed := of_decide_eq_true (List.mem_filter.mp contains).2
    simpa [keep] using allowed
  have cap := card_le_card scope
  rw [List.toFinset_card_of_nodup nodup, card_pair ne] at cap
  have eq₁ := fwd.eq_of_length_le (by simpa using cap)
  have eq₂ := back.eq_of_length_le (by simpa using cap)
  exact ne (List.cons.inj (eq₁.trans eq₂.symm)).1

private theorem sum_count {n : ℕ} (w : List (Segment n)) : (∑ u : Segment n, w.count u) = w.length := by
  classical
  induction w with
  | nil => simp
  | cons x w ih =>
    simp only [List.count_cons, List.length_cons, sum_add_distrib]
    rw [ih]
    have extra : (∑ a : Segment n, if x == a then (1 : ℕ) else 0) = 1 := by simp
    rw [extra]

private theorem pair_in_three {α : Type*} (a b : α) (xs ys : List α)
    (one : a ∈ xs ∨ a ∈ ys) (two : b ∈ xs ∨ b ∈ ys)
    (covered : a ∈ xs ∨ b ∈ xs) : [a,b].Sublist (xs ++ ys ++ xs) := by
  have left {x : α} (h : x ∈ xs) : [x].Sublist xs := List.singleton_sublist.mpr h
  have middle {x : α} (h : x ∈ ys) : [x].Sublist ys := List.singleton_sublist.mpr h
  rcases covered with first | last
  · rcases two with endIn | midIn
    · exact ((left first).append (List.nil_sublist ys)).append (left endIn)
    · exact ((left first).append (middle midIn)).append (List.nil_sublist xs)
  · rcases one with firstIn | midIn
    · exact ((left firstIn).append (List.nil_sublist ys)).append (left last)
    · exact ((List.nil_sublist xs).append (middle midIn)).append (left last)

/-- The symmetric two-letter supersequence threshold is exactly a vertex-cover threshold. -/
theorem vertex_cover_supersequence {n : ℕ} (E : Finset (Pair n))
    (simple : ∀ e ∈ E, e.1 < e.2) (t : ℕ) :
    (∃ w : List (Segment n), supersequence E w ∧ w.length ≤ n + t) ↔
      ∃ C : Column n, cover E C ∧ C.card ≤ t := by
  classical
  constructor
  · rintro ⟨w, ⟨all, edges⟩, budget⟩
    let C : Column n := univ.filter fun u => 2 ≤ w.count u
    have cv : cover E C := by
      intro e he
      have rep := opposite_orders_repeat _ _ (ne_of_lt (simple e he)) w (edges e he).1 (edges e he).2
      simpa [C] using rep
    have count : n + C.card ≤ w.length := by
      rw [← sum_count w]
      have bound (u : Segment n) : 1 + (if u ∈ C then 1 else 0) ≤ w.count u := by
        have present : 0 < w.count u := List.count_pos_iff.mpr (all u)
        by_cases h : u ∈ C
        · have enough : 2 ≤ w.count u := (mem_filter.mp h).2
          simp [h,enough]
        · simpa [h] using Nat.succ_le_of_lt present
      have sum_bound := sum_le_sum (fun u _ => bound u) (s := univ)
      simpa [sum_add_distrib] using sum_bound
    exact ⟨C, cv, by omega⟩
  · rintro ⟨C, cv, bound⟩
    let complement : Column n := univ \ C
    let xs := C.toList
    let ys := complement.toList
    have each (u : Segment n) : u ∈ xs ∨ u ∈ ys := by
      simpa [xs,ys,complement] using em (u ∈ C)
    refine ⟨xs ++ ys ++ xs, ⟨?_, ?_⟩, ?_⟩
    · intro u
      rcases each u with first | middle
      · simp [first]
      · simp [middle]
    · intro e he
      have pair := cv e he
      exact ⟨pair_in_three e.1 e.2 xs ys (each e.1) (each e.2) (by simpa [xs] using pair),
        pair_in_three e.2 e.1 xs ys (each e.2) (each e.1) (by simpa [xs,or_comm] using pair)⟩
    · have sizes : complement.card + C.card = n := by
        simp [complement, card_sdiff_of_subset (subset_univ C), Nat.sub_add_cancel (by simpa using card_le_univ (s := C))]
      simp only [List.length_append, xs,ys,Finset.length_toList]
      omega

end SegmentSkeletons

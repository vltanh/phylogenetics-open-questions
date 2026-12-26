module
public import LcsNullTail.Defs
import all LcsNullTail.Defs
public noncomputable section

namespace LcsNullTail

private theorem words_zero (q : ℕ) : words q 0 = [[]] := rfl

private theorem words_succ (q n : ℕ) :
    words q (n + 1) =
      (words q n).flatMap fun x => (List.range q).map fun a => x ++ [a] := rfl

private theorem survival_zero (q : ℕ) (R : List Word) :
    survival q R 0 = if [] ∈ R then 0 else 1 := by
  simp [survival, Bool.cond_eq_ite]

private theorem survival_succ (q : ℕ) (R : List Word) (N : ℕ) :
    survival q R (N + 1) = if [] ∈ R then 0 else
      ((List.range q).map fun a => survival q (R.map (consume a)) N).sum := by
  simp [survival, Bool.cond_eq_ite]

private theorem words_cons (q n : ℕ) :
    words q (n + 1) = (List.range q).flatMap fun a => (words q n).map (List.cons a) := by
  induction n with
  | zero =>
    simp only [words_succ, words_zero, List.flatMap_singleton, List.nil_append, List.map_cons, List.map_nil]
    exact List.map_eq_flatMap
  | succ n ih =>
    conv_lhs => rw [words_succ, ih, List.flatMap_assoc]
    conv_rhs => rw [words_succ]
    simp only [List.flatMap_map, Function.comp_def, List.map_flatMap, List.map_map]
    rfl

private theorem consume_sublist (a : ℕ) (w y : Word) :
    (consume a w).Sublist y ↔ w.Sublist (a :: y) := by
  cases w with
  | nil => simp [consume]
  | cons b w =>
    by_cases h : a = b
    · subst b
      simp [consume]
    · simp [consume, h, Ne.symm h, List.cons_sublist_cons']

private theorem survival_count (q : ℕ) (R : List Word) (N : ℕ) :
    survival q R N = ((words q N).filter fun y =>
      decide (¬ ∃ w ∈ R, w.Sublist y)).length := by
  induction N generalizing R with
  | zero =>
    simp only [survival_zero, words_zero, List.filter_cons, List.filter_nil, List.sublist_nil]
    by_cases h : [] ∈ R
    · simp [h]
    · simp [h]
  | succ N ih =>
    by_cases h : [] ∈ R
    · have forbids (y : Word) : ∃ w ∈ R, w.Sublist y :=
        ⟨[], h, List.nil_sublist _⟩
      simp [survival_succ, h, forbids]
    · rw [survival_succ, ite_eq_right h, words_cons, List.filter_flatMap, List.length_flatMap]
      apply congrArg List.sum
      rw [List.map_congr_left]
      intro a _
      rw [ih]
      have found (y : Word) :
          (∃ w ∈ R.map (consume a), w.Sublist y) ↔ ∃ w ∈ R, w.Sublist (a :: y) := by
        simp only [List.mem_map]
        constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, hs⟩
          exact ⟨w, hw, (consume_sublist a w y).mp hs⟩
        · rintro ⟨w, hw, hs⟩
          exact ⟨_, ⟨w, hw, rfl⟩, (consume_sublist a w y).mpr hs⟩
      simp only [List.filter_map, Function.comp_def, List.length_map]
      apply congrArg fun p => ((words q N).filter p).length
      funext y
      simp only [found]

private theorem patterns_common (x y : Word) (l : ℕ) :
    (∃ w ∈ patterns x l, w.Sublist y) ↔ common x y l := by
  simp [patterns, List.mem_filter, common, and_assoc, and_left_comm, List.mem_sublists]

theorem finite_null_cdf (q n N l : ℕ) (_hq : 0 < q) (_hl : 1 ≤ l) (_hn : l ≤ n)
    (_hN : n ≤ N) :
    lessCount q n N l = ((words q n).map (fun x => survival q (patterns x l) N)).sum := by
  classical
  rw [lessCount, List.length_flatMap]
  apply congrArg List.sum
  rw [List.map_congr_left]
  intro x _
  rw [survival_count]
  congr 2
  funext y
  simp only [patterns_common]

end LcsNullTail

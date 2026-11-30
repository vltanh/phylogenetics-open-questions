import MedianBarrier.Defs

namespace MedianBarrier

lemma delete_columns_words {α : Type*} (w : List α) :
    leftWord (deleteColumns w) = w ∧ rightWord (deleteColumns w) = [] := by
  induction w with
  | nil => simp [leftWord, rightWord, deleteColumns]
  | cons x w ih => simpa [leftWord, rightWord, deleteColumns] using ih

lemma delete_columns_cost {α : Type*} (d : α → α → ℕ) (g : ℕ) (w : List α) :
    alignmentCost d g (deleteColumns w) = g * w.length := by
  induction w with
  | nil => simp [deleteColumns, alignmentCost]
  | cons x w ih =>
    change g + alignmentCost d g (deleteColumns w) = g * (w.length + 1)
    rw [ih]
    ring

lemma cost_right_empty {α : Type*} (d : α → α → ℕ) (g : ℕ)
    (a : List (Column α)) (h : rightWord a = []) :
    alignmentCost d g a = g * (leftWord a).length := by
  revert h
  induction a with
  | nil => intro h; simp [alignmentCost, leftWord]
  | cons c a ih =>
    intro h
    rcases c with ⟨l, r⟩
    cases r with
    | some y => simp [rightWord] at h
    | none =>
      have ht : rightWord a = [] := by simpa [rightWord] using h
      have hi := ih ht
      cases l with
      | none => simpa [alignmentCost, columnCost, leftWord] using hi
      | some x =>
        change g + alignmentCost d g a = g * ((leftWord a).length + 1)
        rw [hi]
        ring

lemma edit_delete_all {α : Type*} (d : α → α → ℕ) (g : ℕ)
    (w : List α) (y : α) : editTo d g w y ≤ g * (w.length + 1) := by
  induction w with
  | nil => simp [editTo]
  | cons x w ih =>
    calc
      editTo d g (x :: w) y ≤ g + editTo d g w y := min_le_right _ _
      _ ≤ g + g * (w.length + 1) := Nat.add_le_add_left ih g
      _ = g * ((x :: w).length + 1) := by simp [Nat.mul_add]; omega

/- Every ordinary alignment of an arbitrary first word to one letter is
   bounded below by the DP value, including alignments with empty columns. -/
theorem edit_le_alignment {α : Type*} (d : α → α → ℕ) (g : ℕ)
    (a : List (Column α)) (y : α) (h : rightWord a = [y]) :
    editTo d g (leftWord a) y ≤ alignmentCost d g a := by
  revert h
  induction a with
  | nil => intro h; simp [rightWord] at h
  | cons c a ih =>
    intro h
    rcases c with ⟨l, r⟩
    cases r with
    | none =>
      have ht : rightWord a = [y] := by simpa [rightWord] using h
      have hi := ih ht
      cases l with
      | none => simpa [leftWord, alignmentCost, columnCost] using hi
      | some x =>
        calc
          editTo d g (leftWord ((some x, none) :: a)) y
              ≤ g + editTo d g (leftWord a) y := by
                simpa [leftWord, editTo] using
                  (min_le_right (d x y + g * (leftWord a).length)
                    (g + editTo d g (leftWord a) y))
          _ ≤ g + alignmentCost d g a := Nat.add_le_add_left hi g
          _ = alignmentCost d g ((some x, none) :: a) := by
            simp [alignmentCost, columnCost]
    | some z =>
      have hz : z = y ∧ rightWord a = [] := by simpa [rightWord] using h
      rcases hz with ⟨rfl, hz⟩
      have hc := cost_right_empty d g a hz
      cases l with
      | none =>
        have hb := edit_delete_all d g (leftWord a) z
        simp only [leftWord, List.filterMap_cons, alignmentCost, List.map_cons,
          List.sum_cons, columnCost]
        change editTo d g (leftWord a) z ≤ g + alignmentCost d g a
        rw [hc]
        simpa [Nat.mul_add, Nat.add_comm] using hb
      | some x =>
        change min (d x z + g * (leftWord a).length)
          (g + editTo d g (leftWord a) z) ≤ d x z + alignmentCost d g a
        rw [hc]
        exact min_le_left _ _

theorem edit_attained {α : Type*} (d : α → α → ℕ) (g : ℕ)
    (w : List α) (y : α) :
    ∃ a : List (Column α), leftWord a = w ∧ rightWord a = [y] ∧
      alignmentCost d g a = editTo d g w y := by
  induction w with
  | nil => exact ⟨[(none, some y)], by simp [leftWord], by simp [rightWord], rfl⟩
  | cons x w ih =>
    by_cases h : d x y + g * w.length ≤ g + editTo d g w y
    · refine ⟨(some x, some y) :: deleteColumns w, ?_, ?_, ?_⟩
      · simpa [leftWord] using congrArg (List.cons x) (delete_columns_words w).1
      · simpa [rightWord] using congrArg (List.cons y) (delete_columns_words w).2
      · simp only [alignmentCost, List.map_cons, List.sum_cons, columnCost]
        change d x y + alignmentCost d g (deleteColumns w) =
          min (d x y + g * w.length) (g + editTo d g w y)
        rw [delete_columns_cost, min_eq_left h]
    · rcases ih with ⟨a, ha, hb, hc⟩
      refine ⟨(some x, none) :: a, ?_, ?_, ?_⟩
      · simpa [leftWord] using congrArg (List.cons x) ha
      · simpa [rightWord] using hb
      · change g + alignmentCost d g a =
          min (d x y + g * w.length) (g + editTo d g w y)
        rw [hc, min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge h))]

theorem edit_to_is_column_minimum {α : Type*} (d : α → α → ℕ) (g : ℕ)
    (w : List α) (y : α) :
    (∀ a : List (Column α), leftWord a = w → rightWord a = [y] →
      editTo d g w y ≤ alignmentCost d g a) ∧
    (∃ a : List (Column α), leftWord a = w ∧ rightWord a = [y] ∧
      alignmentCost d g a = editTo d g w y) := by
  refine ⟨?_, edit_attained d g w y⟩
  intro a ha hb
  simpa [ha] using edit_le_alignment d g a y hb

lemma edit_length_bound {α : Type*} (d : α → α → ℕ) (g : ℕ)
    (w : List α) (y : α) : g * w.length ≤ editTo d g w y + g := by
  induction w with
  | nil => simp
  | cons x w ih =>
    by_cases h : d x y + g * w.length ≤ g + editTo d g w y
    · simp only [List.length_cons, editTo, min_eq_left h]
      nlinarith
    · simp only [List.length_cons, editTo,
        min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge h))]
      nlinarith

theorem nonsingleton_edit_lower {α : Type*} (d : α → α → ℕ) (g : ℕ)
    (w : List α) (y : α) (h : w.length ≠ 1) : g ≤ editTo d g w y := by
  by_cases hz : w.length = 0
  · have hw : w = [] := List.length_eq_zero_iff.mp hz
    simp [hw, editTo]
  · have hl : 2 ≤ w.length := by omega
    have hb := edit_length_bound d g w y
    have hm := Nat.mul_le_mul_left g hl
    nlinarith

lemma edit_singleton {α : Type*} (d : α → α → ℕ) (g : ℕ)
    (x y : α) (h : d x y ≤ 2 * g) : editTo d g [x] y = d x y := by
  simpa [editTo, two_mul] using min_eq_left h

end MedianBarrier

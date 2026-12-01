import LabeledRF.Defs

namespace LabeledRF

theorem runs_stutter (color x : Bool) («prefix» suffix : List Bool) :
    runs color («prefix» ++ x :: x :: suffix) =
      runs color («prefix» ++ x :: suffix) := by
  induction «prefix» with
  | nil => simp [runs]
  | cons a «prefix» ih =>
      cases «prefix» with
      | nil => simp only [List.cons_append, List.nil_append, runs] at *; omega
      | cons b «prefix» =>
          simp only [List.cons_append, runs] at *
          omega

theorem runs_change_le (color x y : Bool) («prefix» suffix : List Bool) :
    runs color («prefix» ++ x :: suffix) ≤
      runs color («prefix» ++ y :: suffix) + 1 := by
  induction «prefix» with
  | nil =>
      cases suffix with
      | nil => cases color <;> cases x <;> cases y <;> simp [runs]
      | cons z suffix =>
          cases color <;> cases x <;> cases y <;> cases z <;>
            simp [runs] <;> omega
  | cons a «prefix» ih =>
      cases «prefix» with
      | nil =>
          cases suffix with
          | nil => cases color <;> cases a <;> cases x <;> cases y <;> simp [runs]
          | cons z suffix =>
              cases color <;> cases a <;> cases x <;> cases y <;> cases z <;>
                simp [runs] <;> omega
      | cons b «prefix» =>
          simp only [List.cons_append, runs] at *
          omega

theorem star_zero_run {a : Core} (h : a.shape = none) :
    ∃ color : Bool, runs color a.word = 0 := by
  have hlen := a.star_iff.mp h
  obtain ⟨color, hword⟩ := List.length_eq_one_iff.mp hlen
  cases color
  · exact ⟨true, by simp [hword, runs]⟩
  · exact ⟨false, by simp [hword, runs]⟩

theorem barrier_le_color (a b : Core) (color : Bool) :
    barrierCost a b ≤ runs color a.word + runs color b.word := by
  cases color
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem alternating_length (n : Nat) (color : Bool) :
    (alternating n color).length = n := by
  induction n generalizing color with
  | zero => rfl
  | succ n ih => simp [alternating, ih]

theorem alternating_runs_pair (n : Nat) (color : Bool) :
    runs false (alternating n color) +
      runs false (alternating n (!color)) = n ∧
    runs true (alternating n color) +
      runs true (alternating n (!color)) = n := by
  induction n generalizing color with
  | zero => simp [alternating, runs]
  | succ n ih =>
      cases n with
      | zero => cases color <;> simp [alternating, runs]
      | succ n =>
          have h := ih color
          cases color <;> simp [alternating, runs] at * <;> omega

/-- Opposite alternating words attain the color contribution m for every m,
including both parities, without a separate majority convention. -/
theorem alternating_barrier (n : Nat) (color : Bool) :
    min (runs false (alternating n color) +
          runs false (alternating n (!color)))
        (runs true (alternating n color) +
          runs true (alternating n (!color))) = n := by
  rcases alternating_runs_pair n color with ⟨h0, h1⟩
  rw [h0, h1, min_self]

theorem alternating_cost (n : Nat) (color : Bool) (hn : 1 ≤ n) :
    caterpillarCost (alternating n color) (alternating n (!color)) = 3 * n - 2 := by
  simp only [caterpillarCost, alternating_length, alternating_barrier]
  omega

end LabeledRF

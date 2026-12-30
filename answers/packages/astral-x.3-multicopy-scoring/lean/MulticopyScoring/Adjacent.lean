module

public import MulticopyScoring.Model

@[expose] public section

noncomputable section
open Finset MulticopyScoringDraft

namespace MulticopyScoring

variable {C : Type*} [DecidableEq C]

private theorem adjacent_drop (x : C) (xs m : List C) (hx : x ∉ m) :
    ((adjacent (x :: xs)).filter (fun p => decide (p.1 ∈ m ∧ p.2 ∈ m))) =
      ((adjacent xs).filter (fun p => decide (p.1 ∈ m ∧ p.2 ∈ m))) := by
  cases xs <;> simp [adjacent, hx]

private theorem adjacent_prefix (xs ys m : List C) (h : ∀ x ∈ xs, x ∉ m) :
    ((adjacent (xs ++ ys)).filter (fun p => decide (p.1 ∈ m ∧ p.2 ∈ m))) =
      ((adjacent ys).filter (fun p => decide (p.1 ∈ m ∧ p.2 ∈ m))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [List.cons_append, adjacent_drop _ _ _ (h x (by simp))]
      apply ih
      exact fun a ha => h _ (by simp [ha])

private theorem adjacent_middle (xs ys m : List C) (h : ∀ x ∈ xs, x ∈ m)
    (ht : ∀ y ∈ ys, y ∉ m) :
    ((adjacent (xs ++ ys)).filter (fun p => decide (p.1 ∈ m ∧ p.2 ∈ m))) =
      adjacent xs := by
  induction xs with
  | nil => simpa [adjacent] using adjacent_prefix ys [] m ht
  | cons x xs ih =>
      cases xs with
      | nil =>
          cases ys with
          | nil => rfl
          | cons y ys =>
              have hy := ht y (by simp)
              have hdrop := adjacent_prefix (y :: ys) [] m ht
              simp [adjacent, hy] at hdrop ⊢
              assumption
      | cons y xs =>
          have hx := h x (by simp)
          have hy := h y (by simp)
          have hh := ih (fun a ha => h _ (by simp [ha]))
          simp [adjacent, hx, hy] at hh ⊢
          exact hh

/-- `lem:inside` Count adjacent pairs wholly inside a contiguous copy block. -/
theorem interior_adjacent_occurrences {Copy : Type*} [DecidableEq Copy]
    (leading middle trailing : List Copy) (unique : (leading ++ middle ++ trailing).Nodup) :
    ((adjacent (leading ++ middle ++ trailing)).filter
      (fun pair => decide (pair.1 ∈ middle ∧ pair.2 ∈ middle))).length =
      middle.length - 1 := by
  obtain ⟨h, _, htrail⟩ := List.nodup_append.mp unique
  obtain ⟨_, _, hlead⟩ := List.nodup_append.mp h
  have ha : ∀ x ∈ leading, x ∉ middle := by
    exact fun x hx hm => hlead x hx x hm rfl
  have hb : ∀ x ∈ trailing, x ∉ middle := by
    exact fun x hx hm => htrail x (by simp [hm]) x hx rfl
  rw [List.append_assoc, adjacent_prefix _ _ _ ha,
    adjacent_middle middle trailing middle (by simp) hb]
  simp [adjacent]

/-- `lem:inside` The signed coefficient is the indicator of a positive visit count. -/
theorem descendant_signed_coefficient (visits : ℕ) :
    speciesCoefficient visits (visits - 1) = if 0 < visits then 1 else 0 := by
  unfold speciesCoefficient
  split <;> omega

/-- `lem:inside` Group signed coefficients by candidate color. -/
theorem descendant_colored_sum {Species : Type*} [DecidableEq Species]
    (all : Finset Species) (color : Species → Fin 3) (i : Fin 3) (visits : Species → ℕ) :
    (∑ s ∈ all.filter (fun s => color s = i), speciesCoefficient (visits s) (visits s - 1)) =
      (ColorCount (all.filter fun s => 0 < visits s) color i : ℤ) := by
  simp_rw [descendant_signed_coefficient, sum_boole]
  simp [ColorCount, filter_filter, and_comm]

end MulticopyScoring

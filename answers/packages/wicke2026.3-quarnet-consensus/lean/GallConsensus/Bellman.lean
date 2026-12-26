module

public import GallConsensus.Defs

@[expose] public section

namespace GallConsensus
open Finset
variable {α : Type*} [DecidableEq α]

theorem completion_toFinset {R : Finset α} {xs : List α} (h : Completion R xs) :
    xs.toFinset = R := by
  induction h with
  | nil => rfl
  | @cons R x xs hx h ih =>
      simpa [ih] using insert_erase hx

theorem completion_nodup {R : Finset α} {xs : List α} (h : Completion R xs) : xs.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | @cons R x xs hx h ih =>
      apply List.nodup_cons.mpr
      refine ⟨?_, ih⟩
      intro hmem
      have : x ∈ xs.toFinset := List.mem_toFinset.mpr hmem
      rw [completion_toFinset h] at this
      exact (mem_erase.mp this).1 rfl

theorem completion_of_nodup {xs : List α} (h : xs.Nodup) : Completion xs.toFinset xs := by
  induction xs with
  | nil => exact Completion.nil
  | cons x xs ih =>
      have hd := List.nodup_cons.mp h
      have hx : x ∉ xs.toFinset := by simpa using hd.1
      apply Completion.cons (by simp)
      simpa [Finset.erase_insert hx] using ih hd.2

theorem best_le_route (step : Finset α → α → ℕ) (fuel : ℕ) (S R : Finset α)
    (xs : List α) (h : Completion R xs) (bound : R.card ≤ fuel) :
    best step fuel S R ≤ routeCost step S xs := by
  induction fuel generalizing S R xs with
  | zero => simp [best]
  | succ k ih =>
      cases h with
      | nil => simp [best, routeCost]
      | @cons R x xs hx ht =>
          have nh : R.Nonempty := ⟨x, hx⟩
          have small : (R.erase x).card ≤ k := by
            have he := card_erase_of_mem hx
            have hp : 0 < R.card := nh.card_pos
            omega
          have low := ih (insert x S) (R.erase x) xs ht small
          have choose := inf'_le (fun y => step S y + best step k (insert y S) (R.erase y)) hx
          simp only [best, dite_eq_left nh, routeCost]
          exact le_trans choose (Nat.add_le_add_left low _)

theorem best_attained (step : Finset α → α → ℕ) (fuel : ℕ) (S R : Finset α)
    (bound : R.card ≤ fuel) :
    ∃ xs : List α, Completion R xs ∧ routeCost step S xs = best step fuel S R := by
  induction fuel generalizing S R with
  | zero =>
      have hr : R = ∅ := card_eq_zero.mp (by omega)
      subst R
      exact ⟨[], Completion.nil, rfl⟩
  | succ k ih =>
      by_cases nh : R.Nonempty
      · obtain ⟨x, hx, chosen⟩ := exists_mem_eq_inf' nh
          (fun y => step S y + best step k (insert y S) (R.erase y))
        have small : (R.erase x).card ≤ k := by
          have he := card_erase_of_mem hx
          have hp := nh.card_pos
          omega
        obtain ⟨xs, hs, hv⟩ := ih (insert x S) (R.erase x) small
        refine ⟨x :: xs, Completion.cons hx hs, ?_⟩
        simp only [best, dite_eq_left nh, routeCost, hv]
        exact chosen.symm
      · have hr : R = ∅ := not_nonempty_iff_eq_empty.mp nh
        subst R
        exact ⟨[], Completion.nil, by simp [best, routeCost]⟩

theorem exact_optimum (step : Finset α → α → ℕ) (U : Finset α) :
    ∃ xs : List α, xs.Nodup ∧ xs.toFinset = U ∧
      routeCost step ∅ xs = best step U.card ∅ U ∧
      ∀ ys : List α, ys.Nodup → ys.toFinset = U →
        routeCost step ∅ xs ≤ routeCost step ∅ ys := by
  obtain ⟨xs, hx, hv⟩ := best_attained step U.card ∅ U le_rfl
  refine ⟨xs, completion_nodup hx, completion_toFinset hx, hv, ?_⟩
  intro ys hy eq
  have complete : Completion U ys := eq ▸ completion_of_nodup hy
  rw [hv]
  exact best_le_route step U.card ∅ U ys complete le_rfl

theorem state_count {α : Type*} [DecidableEq α] (U : Finset α) : U.powerset.card = 2 ^ U.card := by simp

end GallConsensus

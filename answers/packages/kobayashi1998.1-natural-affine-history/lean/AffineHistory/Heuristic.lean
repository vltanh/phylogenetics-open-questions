module
public import AffineHistory.Main
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public section
namespace AffineHistory

theorem read_direction {k} (h : List (Mask k)) (i j : Fin k) :
    readDirection h i j = direction (ages h) i j := by
  simp [readDirection, direction, active_iff]

theorem move_direction {k α} (a : Ages k) (col : Column k α) (i j : Fin k) :
    direction (move a (support col)) i j = dirStep (direction a i j) (col i) (col j) := by
  cases hi : col i <;> cases hj : col j <;> simp [dirStep, direction, move, support, hi, hj]

theorem best_step {α} (c : Costs α) (q : Dir) (x y : Option α) (xs ys : List α) :
    best c q (attach x xs) (attach y ys) ≤
      costStep c q x y + best c (dirStep q x y) xs ys := by
  cases x with
  | none =>
    cases y with
    | none => simp [attach, costStep, dirStep]
    | some y =>
      cases xs with
      | nil => simp [attach, best, costStep, dirStep]
      | cons x xs =>
        simp only [attach, best.eq_4, costStep, dirStep]
        exact (min_le_right _ _).trans (min_le_left _ _)
  | some x =>
    cases y with
    | none =>
      cases ys with
      | nil => simp [attach, best, costStep, dirStep]
      | cons y ys => simp only [attach, best.eq_4, costStep, dirStep]; exact min_le_left _ _
    | some y =>
      simp only [attach, best.eq_4, costStep, dirStep]
      exact (min_le_right _ _).trans (min_le_right _ _)

private theorem attain {α} (c : Costs α) (q : Dir) (xs ys : List α) :
    ∃ p, isPairAlignment xs ys p ∧ pairCost c q p = best c q xs ys := by
  induction q, xs, ys using best.induct with
  | case1 q => exact ⟨[], by simp [isPairAlignment], by simp [best, pairCost]⟩
  | case2 q x xs ih =>
    obtain ⟨p, ⟨hl, hr, hn⟩, hc⟩ := ih
    exact ⟨(some x, none) :: p, by simpa [isPairAlignment, hl, hr] using hn,
      by simp [best, pairCost, costStep, dirStep, hc]⟩
  | case3 q y ys ih =>
    obtain ⟨p, ⟨hl, hr, hn⟩, hc⟩ := ih
    exact ⟨(none, some y) :: p, by simpa [isPairAlignment, hl, hr] using hn,
      by simp [best, pairCost, costStep, dirStep, hc]⟩
  | case4 q x xs y ys ihl ihr ihd =>
    rw [best.eq_4, Nat.min_def]
    split
    · obtain ⟨p, ⟨hl, hr, hn⟩, hc⟩ := ihl
      exact ⟨(some x, none) :: p, by simpa [isPairAlignment, hl, hr] using hn,
        by simp [pairCost, costStep, dirStep, hc]⟩
    · rw [Nat.min_def]
      split
      · obtain ⟨p, ⟨hl, hr, hn⟩, hc⟩ := ihr
        exact ⟨(none, some y) :: p, by simpa [isPairAlignment, hl, hr] using hn,
          by simp [pairCost, costStep, dirStep, hc]⟩
      · obtain ⟨p, ⟨hl, hr, hn⟩, hc⟩ := ihd
        exact ⟨(some x, some y) :: p, by simpa [isPairAlignment, hl, hr] using hn,
          by simp [pairCost, costStep, dirStep, hc]⟩

private theorem bound_pair {α} (c : Costs α) (q : Dir) (p : List (Option α × Option α)) :
    best c q (p.filterMap Prod.fst) (p.filterMap Prod.snd) ≤ pairCost c q p := by
  induction p generalizing q with
  | nil => simp [best, pairCost]
  | cons v p ih =>
    obtain ⟨x,y⟩ := v
    have hs := best_step c q x y (p.filterMap Prod.fst) (p.filterMap Prod.snd)
    have ht := Nat.add_le_add_left (ih (dirStep q x y)) (costStep c q x y)
    convert hs.trans ht using 1 <;> cases x <;> cases y <;> rfl

/-- The recurrence returns the attained minimum over all global pair alignments,
    initialized in the specified boundary direction. -/
theorem pair_optimum {α} (c : Costs α) (q : Dir) (xs ys : List α) :
    IsLeast {n | ∃ p, isPairAlignment xs ys p ∧ pairCost c q p = n} (best c q xs ys) := by
  refine ⟨attain c q xs ys, ?_⟩
  rintro n ⟨p, ⟨hl, hr, _⟩, rfl⟩
  simpa only [← hl, ← hr] using bound_pair c q p

private theorem sum_split {k} (x y : Fin k → Fin k → Nat) :
    pairSum (fun i j => x i j + y i j) = pairSum x + pairSum y := by
  simp [pairSum, Finset.sum_add_distrib]

private theorem sum_mono {k} {x y : Fin k → Fin k → Nat} (h : ∀ i j, x i j ≤ y i j) :
    pairSum x ≤ pairSum y := by
  apply Finset.sum_le_sum
  intro i _
  exact Finset.sum_le_sum (fun j _ => h i j)

/-- The estimator is zero at a terminal state and is consistent on every edge
    of the shape-augmented alignment graph. -/
theorem heuristic_consistent {k α} (c : Costs α) (a : Ages k)
    (col : Column k α) (xs : Fin k → List α) :
    heuristic c a (fun _ => []) = 0 ∧
    heuristic c a (fun i => attach (col i) (xs i)) ≤
      edge c a col + heuristic c (move a (support col)) xs := by
  constructor
  · simp [heuristic, pairSum, best]
  · unfold heuristic edge
    rw [← sum_split]
    apply sum_mono
    intro i j
    rw [move_direction]
    exact best_step c _ _ _ _ _

/-- For every completion of actual word suffixes, the priority estimate is at
    most the sum of its directly scored natural pair projections. -/
theorem heuristic_admissible {k α} (c : Costs α) (h : List (Mask k)) (f : List (Column k α)) :
    heuristic c (ages h) (words f) ≤ projectedCost c h f := by
  unfold heuristic projectedCost
  apply sum_mono
  intro i j
  rw [read_direction]
  induction f generalizing h with
  | nil => simp [words, best, pairCost]
  | cons col rest ih =>
    have hc (t : Fin k) : words (col :: rest) t = attach (col t) (words rest t) := by
      cases ht : col t <;> simp [words, attach, ht]
    simp only [hc, List.map_cons, pairCost]
    apply (best_step _ _ _ _ _ _).trans
    apply Nat.add_le_add_left
    rw [← move_direction, move_ages]
    exact ih _

end AffineHistory

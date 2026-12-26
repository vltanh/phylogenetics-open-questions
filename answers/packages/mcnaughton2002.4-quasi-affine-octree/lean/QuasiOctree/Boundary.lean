module

public import QuasiOctree.Suffix

public section

open scoped BigOperators

namespace QuasiOctree

noncomputable section

private abbrev P := boundaryInstance
private abbrev T : Mask 2 := Finset.univ
private abbrev first : Coordinate 2 := ![1, 0]
private abbrev last : Coordinate 2 := ![2, 0]
private abbrev left : Mask 2 := {0}
private abbrev right : Mask 2 := {1}
private abbrev diagonal : Mask 2 := {0, 1}

private instance (Q : Problem 2) (x : Coordinate 2) : Decidable (boundedOn Q T x) := by
  unfold boundedOn
  infer_instance

private instance (Q : Problem 2) (x : Coordinate 2) : Decidable (finishedOn Q T x) := by
  unfold finishedOn
  infer_instance

private instance (Q : Problem 2) (x : Coordinate 2) (a : Mask 2) : Decidable (legal Q T x a) := by
  unfold legal
  infer_instance

private instance (Q : Problem 2) (x : Coordinate 2) (path : List (Mask 2)) :
    Decidable (completion Q T x path) := by
  induction path generalizing x with
  | nil => change Decidable (finishedOn Q T x); infer_instance
  | cons a path ih =>
    change Decidable (legal Q T x a ∧ completion Q T (advance x a) path)
    exact @instDecidableAnd _ _ (inferInstance : Decidable (legal Q T x a)) (ih (advance x a))

private theorem first_paths (path : List (Mask 2)) (hp : completion P T first path) :
    path = [left, right] ∨ path = [right, left] ∨ path = [diagonal] := by
  have hlen := completion_length P T first path hp
  have hbudget : remaining P T first = 2 := by norm_num [remaining, Fin.sum_univ_two, boundaryInstance]
  rw [hbudget] at hlen
  cases path with
  | nil =>
    have hf : ¬ completion P T first [] := by decide
    exact (hf hp).elim
  | cons a path =>
    cases path with
    | nil =>
      have ha : ∀ a : Mask 2, completion P T first [a] → a = diagonal := by decide
      exact Or.inr (Or.inr (by rw [ha a hp]))
    | cons b rest =>
      have hnil : rest = [] := by
        apply List.length_eq_zero_iff.mp
        simp only [List.length_cons] at hlen
        omega
      subst rest
      have hab : ∀ a b : Mask 2, completion P T first [a, b] →
          (a = left ∧ b = right) ∨ (a = right ∧ b = left) := by decide
      rcases hab a b hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)

private theorem last_path (path : List (Mask 2)) (hp : completion P T last path) : path = [right] := by
  have hlen := completion_length P T last path hp
  have hbudget : remaining P T last = 1 := by norm_num [remaining, Fin.sum_univ_two, boundaryInstance]
  rw [hbudget] at hlen
  cases path with
  | nil =>
    have hf : ¬ completion P T last [] := by decide
    exact (hf hp).elim
  | cons a rest =>
    have hnil : rest = [] := by
      apply List.length_eq_zero_iff.mp
      simp only [List.length_cons] at hlen
      omega
    subst rest
    have ha : ∀ a : Mask 2, completion P T last [a] → a = right := by decide
    rw [ha a hp]

private theorem pairs_two : pairs T = {((0 : Fin 2), (1 : Fin 2))} := by decide

private theorem first_cost_lr (p : Mask 2) :
    cost P T first p [left, right] = if 0 ∈ p ∧ 1 ∉ p then 7 else 12 := by
  by_cases h₀ : (0 : Fin 2) ∈ p <;> by_cases h₁ : (1 : Fin 2) ∈ p <;>
    norm_num [cost, column, pairs_two, pairColumn, boundaryInstance, h₀, h₁]

private theorem first_cost_rl (p : Mask 2) :
    cost P T first p [right, left] = if 1 ∈ p ∧ 0 ∉ p then 7 else 12 := by
  by_cases h₀ : (0 : Fin 2) ∈ p <;> by_cases h₁ : (1 : Fin 2) ∈ p <;>
    norm_num [cost, column, pairs_two, pairColumn, boundaryInstance, h₀, h₁]

private theorem first_cost_diagonal (p : Mask 2) :
    cost P T first p [diagonal] = 20 := by
  norm_num [cost, column, pairs_two, pairColumn, boundaryInstance]

private theorem last_cost_r (p : Mask 2) :
    cost P T last p [right] = if 1 ∈ p ∧ 0 ∉ p then 1 else 6 := by
  by_cases h₀ : (0 : Fin 2) ∈ p <;> by_cases h₁ : (1 : Fin 2) ∈ p <;>
    norm_num [cost, column, pairs_two, pairColumn, boundaryInstance, h₀, h₁]

private theorem first_lower (p : Mask 2) : 7 ≤ suffix P T first p := by
  obtain ⟨path, hp, he⟩ := suffix_attained P T first p (by decide)
  rw [he]
  rcases first_paths path hp with rfl | rfl | rfl
  · rw [first_cost_lr]
    split <;> norm_num
  · rw [first_cost_rl]
    split <;> norm_num
  · rw [first_cost_diagonal]
    norm_num

private theorem last_lower (p : Mask 2) : 1 ≤ suffix P T last p := by
  obtain ⟨path, hp, he⟩ := suffix_attained P T last p (by decide)
  rw [he, last_path path hp, last_cost_r]
  split <;> norm_num

/-- The exact suffix with a live gap can be cheaper than a restarted suffix. -/
theorem fresh_suffix_counterexample :
    suffix boundaryInstance Finset.univ ![1, 0] ∅ = 12 ∧
      suffix boundaryInstance Finset.univ ![1, 0] {0} = 7 := by
  have hp : completion P T first [left, right] := by decide
  constructor
  · apply le_antisymm
    · have hu := suffix_le_cost P T first ∅ hp
      simpa [first_cost_lr] using hu
    · obtain ⟨path, hc, he⟩ := suffix_attained P T first ∅ (by decide)
      rw [he]
      rcases first_paths path hc with rfl | rfl | rfl
      · simp [first_cost_lr]
      · simp [first_cost_rl]
      · rw [first_cost_diagonal]; norm_num
  · apply le_antisymm
    · have hu := suffix_le_cost P T first left hp
      simpa [first_cost_lr] using hu
    · exact first_lower left

/-- Independent free choice of the boundary mask gives an inconsistent coordinate-only bound. -/
theorem free_first_counterexample :
    freeFirst boundaryInstance Finset.univ ![1, 0] = 7 ∧
      freeFirst boundaryInstance Finset.univ ![2, 0] = 1 ∧
      column boundaryInstance Finset.univ ![1, 0] {0} {0} = 1 := by
  have hfirst : IsLeast {v : ℝ | ∃ p : Mask 2, p ⊆ T ∧ suffix P T first p = v} 7 := by
    refine ⟨⟨left, Finset.subset_univ _, fresh_suffix_counterexample.2⟩, ?_⟩
    rintro _ ⟨p, _, rfl⟩
    exact first_lower p
  have hlast : IsLeast {v : ℝ | ∃ p : Mask 2, p ⊆ T ∧ suffix P T last p = v} 1 := by
    refine ⟨⟨right, Finset.subset_univ _, ?_⟩, ?_⟩
    · apply le_antisymm
      · have hu := suffix_le_cost P T last right (path := [right]) (by decide)
        simpa [last_cost_r] using hu
      · exact last_lower right
    · rintro _ ⟨p, _, rfl⟩
      exact last_lower p
  refine ⟨hfirst.csInf_eq, hlast.csInf_eq, ?_⟩
  norm_num [column, pairs_two, pairColumn, boundaryInstance]

end

end QuasiOctree

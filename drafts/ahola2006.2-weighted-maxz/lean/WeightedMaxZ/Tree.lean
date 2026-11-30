module

public import WeightedMaxZ.Defs

@[expose] public section

namespace WeightedMaxZ

noncomputable section

theorem evaluate_append (r : ℝ) (xs ys : List (ℝ × ℝ)) :
    evaluate r (xs ++ ys) = evaluate r xs + evaluate r ys := by
  induction xs with
  | nil => simp [evaluate]
  | cons p ps ih => simp [evaluate, ih, add_assoc]

private theorem exp_distance_add (r a b : ℝ) :
    Real.exp (-(r * (a + b))) = Real.exp (-(r * a)) * Real.exp (-(r * b)) := by
  rw [mul_add, neg_add, Real.exp_add]

theorem evaluate_shift (r e : ℝ) (xs : List (ℝ × ℝ)) :
    evaluate r (shift e xs) = Real.exp (-(r * e)) * evaluate r xs := by
  induction xs with
  | nil => simp [shift, evaluate]
  | cons p ps ih =>
    simp only [shift, List.map_cons, evaluate] at *
    rw [exp_distance_add, ih]
    ring

private theorem evaluate_cross_row (r : ℝ) (x : ℝ × ℝ) (ys : List (ℝ × ℝ)) :
    evaluate r (ys.map (fun y => (x.1 * y.1, x.2 + y.2))) =
      (x.1 * Real.exp (-(r * x.2))) * evaluate r ys := by
  induction ys with
  | nil => simp [evaluate]
  | cons y ys ih =>
    simp only [List.map_cons, evaluate]
    rw [exp_distance_add, ih]
    ring

theorem evaluate_cross (r : ℝ) (xs ys : List (ℝ × ℝ)) :
    evaluate r (crossTerms xs ys) = evaluate r xs * evaluate r ys := by
  induction xs with
  | nil => simp [crossTerms, evaluate]
  | cons x xs ih =>
    simp only [crossTerms, List.flatMap_cons] at *
    rw [evaluate_append, evaluate_cross_row, ih]
    simp only [evaluate]
    ring

/-- Paper Theorem 6(a): equality with the explicitly enumerated leaf depths and
ordered leaf-pair distances, for every tree size and every real mass and rate. -/
theorem tree_eval_correct (r : ℝ) (T : WTree) :
    (treeEval r T).1 = evaluate r (leafTerms T) ∧
    (treeEval r T).2 = evaluate r (pairTerms T) := by
  induction T with
  | tip w => simp [treeEval, leafTerms, pairTerms, evaluate]
  | node a b L R ihL ihR =>
    rcases ihL with ⟨hL₁, hL₂⟩
    rcases ihR with ⟨hR₁, hR₂⟩
    simp only [treeEval, leafTerms, pairTerms]
    dsimp only
    rw [hL₁, hL₂, hR₁, hR₂]
    simp only [evaluate_append, evaluate_cross, evaluate_shift]
    constructor <;> ring

theorem leaf_terms_length (T : WTree) : (leafTerms T).length = leafCount T := by
  induction T with
  | tip w => simp [leafTerms, leafCount]
  | node a b L R ihL ihR => simp [leafTerms, leafCount, shift, ihL, ihR]

private theorem cross_terms_length (xs ys : List (ℝ × ℝ)) :
    (crossTerms xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [crossTerms]
  | cons x xs ih =>
    simp only [crossTerms, List.flatMap_cons, List.length_append,
      List.length_map, List.length_cons] at *
    rw [ih]
    ring

/-- The direct specification contains exactly n² ordered terms; the evaluator
does not construct this list. -/
theorem pair_terms_length (T : WTree) : (pairTerms T).length = (leafCount T) ^ 2 := by
  induction T with
  | tip w => simp [pairTerms, leafCount]
  | node a b L R ihL ihR =>
    simp only [pairTerms]
    dsimp only
    simp only [List.length_append, cross_terms_length, shift, List.length_map,
      leaf_terms_length, ihL, ihR, leafCount]
    ring

/-- Paper Theorem 6(b): exact arithmetic/exponential-call accounting. -/
theorem tree_eval_work (T : WTree) : evalWork T + 13 = 14 * leafCount T := by
  induction T with
  | tip w => norm_num [evalWork, leafCount]
  | node a b L R ihL ihR =>
    simp only [evalWork, leafCount]
    omega

end
end WeightedMaxZ

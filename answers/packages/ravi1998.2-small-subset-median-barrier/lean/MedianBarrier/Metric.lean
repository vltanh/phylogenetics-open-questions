module

public import MedianBarrier.Defs

@[expose] public section
namespace MedianBarrier

@[simp] lemma distance_self {n p : ℕ} (M : ℕ) (x : Letter n p) :
    distance M x x = 0 := by simp [distance]

lemma distance_symmetric {n p : ℕ} (M : ℕ) (x y : Letter n p) :
    distance M x y = distance M y x := by
  by_cases h : x = y
  · subst y; rfl
  have hr := Ne.symm h
  cases x <;> cases y <;> simp_all [distance]

lemma distance_upper {n p : ℕ} (M : ℕ) (x y : Letter n p) :
    distance M x y ≤ 2 * M := by
  by_cases h : x = y
  · simp [h]
  · cases x <;> cases y <;> simp_all [distance] <;> (try split_ifs) <;> omega

lemma distance_positive {n p : ℕ} (M : ℕ) (hM : 3 ≤ M)
    (x y : Letter n p) (h : x ≠ y) : 0 < distance M x y := by
  cases x <;> cases y <;> simp_all [distance] <;> (try split_ifs) <;> omega

lemma distance_triangle {n p : ℕ} (M : ℕ) (hM : 3 ≤ M)
    (x y z : Letter n p) : distance M x z ≤ distance M x y + distance M y z := by
  by_cases hxy : x = y
  · subst y; simp
  by_cases hyz : y = z
  · subst z; simp
  by_cases hxz : x = z
  · subst z; simp
  cases x <;> cases y <;> cases z <;>
    simp_all [distance] <;> (try split_ifs) <;> omega

theorem scoring_is_metric {n p : ℕ} (M : ℕ) (hM : 3 ≤ M) :
    IsMetricScoring (@symbolDistance n p M) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    cases x <;> simp [symbolDistance]
  · intro x y
    cases x <;> cases y <;> simp [symbolDistance, distance_symmetric]
  · intro x y hxy
    cases x with
    | none => cases y <;> simp_all [symbolDistance, gap]; omega
    | some x =>
      cases y with
      | none => simp [symbolDistance, gap]; omega
      | some y => exact distance_positive M hM x y (fun h => hxy (congrArg some h))
  · intro x y z
    cases x with
    | none => cases y <;> cases z <;> simp [symbolDistance]
    | some x =>
      cases z with
      | none => cases y <;> simp [symbolDistance]
      | some z =>
        cases y with
        | none =>
          have h := distance_upper M x z
          simp only [symbolDistance, gap]
          omega
        | some y => exact distance_triangle M hM x y z

theorem scoring_range {n p : ℕ} (M : ℕ) (hM : 3 ≤ M)
    (x y : Option (Letter n p)) (hxy : x ≠ y) :
    M - 1 ≤ symbolDistance M x y ∧ symbolDistance M x y ≤ 3 * M := by
  cases x with
  | none => cases y <;> simp_all [symbolDistance, gap]; omega
  | some x =>
    cases y with
    | none => simp [symbolDistance, gap]; omega
    | some y =>
      have h : x ≠ y := fun h => hxy (congrArg some h)
      cases x <;> cases y <;> simp_all [symbolDistance, distance] <;> (try split_ifs) <;> omega

lemma distance_to_leaf_hub {n p : ℕ} (M : ℕ) (i : Fin n) :
    distance M (.hub : Letter n p) (.leaf i) = M := by simp [distance]

lemma distance_to_leaf_leaf {n p : ℕ} (M : ℕ) (i j : Fin n) :
    distance M (.leaf i : Letter n p) (.leaf j) =
      if i = j then 0 else 2 * (M - 1) := by simp [distance]

lemma distance_to_leaf_decoy {n p : ℕ} (M : ℕ) (S : Block n p) (i : Fin n) :
    distance M (.decoy S) (.leaf i) = if i ∈ S.val then M - 1 else 2 * M := by
  simp [distance]

lemma decoy_leaf_lower {n p : ℕ} (M : ℕ) (S : Block n p) (i : Fin n) :
    M - 1 ≤ distance M (.decoy S) (.leaf i) := by
  rw [distance_to_leaf_decoy]
  split_ifs <;> omega

end MedianBarrier

module

public import MedianBarrier.SharpDefs
public import MedianBarrier.Main

@[expose] public section
namespace MedianBarrier

noncomputable section

open Finset

@[simp] lemma sharp_self {n p : ℕ} (a : ℕ) (x : Letter n p) :
    sharp a x x = 0 := by simp [sharp]

lemma sharp_symmetric {n p : ℕ} (a : ℕ) (x y : Letter n p) :
    sharp a x y = sharp a y x := by
  by_cases h : x = y
  · subst y; rfl
  have hr := Ne.symm h
  cases x <;> cases y <;> simp_all [sharp]

lemma sharp_upper {n p : ℕ} (a : ℕ) (ha : 1 ≤ a) (x y : Letter n p) :
    sharp a x y ≤ 3 * a := by
  by_cases h : x = y
  · simp [h]
  · cases x <;> cases y <;> simp_all [sharp] <;> (try split_ifs) <;> omega

lemma sharp_positive {n p : ℕ} (a : ℕ) (ha : 1 ≤ a)
    (x y : Letter n p) (h : x ≠ y) : 0 < sharp a x y := by
  cases x <;> cases y <;> simp_all [sharp] <;> (try split_ifs) <;> omega

lemma sharp_triangle {n p : ℕ} (a : ℕ) (ha : 1 ≤ a)
    (x y z : Letter n p) : sharp a x z ≤ sharp a x y + sharp a y z := by
  by_cases hxy : x = y
  · subst y; simp
  by_cases hyz : y = z
  · subst z; simp
  by_cases hxz : x = z
  · subst z; simp
  cases x <;> cases y <;> cases z <;>
    simp_all [sharp] <;> (try split_ifs) <;> omega

theorem sharp_is_metric {n p : ℕ} (a : ℕ) (ha : 1 ≤ a) :
    IsMetricScoring (@sharpSymbol n p a) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    cases x <;> simp [sharpSymbol]
  · intro x y
    cases x <;> cases y <;> simp [sharpSymbol, sharp_symmetric]
  · intro x y hxy
    cases x with
    | none => cases y <;> simp_all [sharpSymbol]; omega
    | some x =>
      cases y with
      | none => simp [sharpSymbol]; omega
      | some y => exact sharp_positive a ha x y (fun h => hxy (congrArg some h))
  · intro x y z
    cases x with
    | none => cases y <;> cases z <;> simp [sharpSymbol]
    | some x =>
      cases z with
      | none => cases y <;> simp [sharpSymbol]
      | some z =>
        cases y with
        | none =>
          have h := sharp_upper a ha x z
          simp only [sharpSymbol]
          omega
        | some y => exact sharp_triangle a ha x y z

theorem sharp_range {n p : ℕ} (a : ℕ) (ha : 1 ≤ a)
    (x y : Option (Letter n p)) (hxy : x ≠ y) :
    a ≤ sharpSymbol a x y ∧ sharpSymbol a x y ≤ 3 * a := by
  cases x with
  | none => cases y <;> simp_all [sharpSymbol]; omega
  | some x =>
    cases y with
    | none => simp [sharpSymbol]; omega
    | some y =>
      have h : x ≠ y := fun h => hxy (congrArg some h)
      cases x <;> cases y <;> simp_all [sharpSymbol, sharp] <;> (try split_ifs) <;> omega

end

end MedianBarrier

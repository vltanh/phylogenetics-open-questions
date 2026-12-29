module
public import SplitHexagon.Dart
set_option maxRecDepth 65536
set_option maxHeartbeats 0
@[expose] public section
namespace SplitHexagon

lemma oneStep :
    (links 7).all (fun e => (List.finRange 16).all fun y =>
      decide (distBits e.1 y ≤ distBits e.2.1 y + 1 ∧
        distBits e.2.1 y ≤ distBits e.1 y + 1)) = true := by
  decide +kernel

theorem strict_metric (p : Patch) (x y : V) (hx : live p x = true) (hy : live p y = true) :
    IsLeast {l | DartWalk p x y l} (distBits x y) := by
  have ends := List.all_eq_true.mp (patch_faces p).2.2.2.1
  constructor
  · change DartWalk p x y (distBits x y)
    generalize he : distBits x y = m
    induction m using Nat.strong_induction_on generalizing x with
    | ind m ih =>
      by_cases h : x = y
      · subst x
        have hs : ∀ v, distBits v v = 0 := by decide
        rw [← he,hs]
        exact .nil _
      have r := patch_metric.2.2 p x y hx hy h
      obtain ⟨e,he',step⟩ := List.any_eq_true.mp r
      have live' := ends e he'
      simp only [Bool.and_eq_true] at live'
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at step
      rcases step with ⟨h,d⟩ | ⟨h,d⟩
      · rw [← he,d]
        refine .cons (y := e.2.1) ⟨e,he',by simp [containsPair,h]⟩ ?_
        exact ih (distBits e.2.1 y) (by omega) _ live'.2 rfl
      · rw [← he,d]
        refine .cons (y := e.1) ⟨e,he',by simp [containsPair,h]⟩ ?_
        exact ih (distBits e.1 y) (by omega) _ live'.1.2 rfl
  · intro n h
    change DartWalk p x y n at h
    clear hx hy
    induction h with
    | nil x =>
      have hs : ∀ v, distBits v v = 0 := by decide
      exact le_of_eq (hs _)
    | @cons x z y i j _ ih =>
      obtain ⟨e,he,adj⟩ := j
      have h := ends _ he
      simp only [Bool.and_eq_true, List.contains_iff_mem] at h
      have d := of_decide_eq_true (List.all_eq_true.mp
        (List.all_eq_true.mp oneStep e h.1.1) y (List.mem_finRange _))
      simp only [containsPair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at adj
      rcases adj with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

end SplitHexagon

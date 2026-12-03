import AdaptiveSurvey.Defs

set_option autoImplicit false

namespace AdaptiveSurveyChallenge

open AdaptiveSurvey

open scoped BigOperators

theorem local_martingale {A I : Type} [Fintype A] [Fintype I] [Nonempty I]
    (p : I → A → ℝ) (hp : ∀ i, simplex (p i)) (i : I)
    (hr : 0 < radius (lowerPoint p)) :
    (∀ j, 0 ≤ localMass (lowerPoint p) (p i) j) ∧
      (∑ j : A, localMass (lowerPoint p) (p i) j) = 1 ∧
      (∀ j, simplex (localVertex (lowerPoint p) j)) ∧
      ∀ a, (∑ j : A, localMass (lowerPoint p) (p i) j *
        localVertex (lowerPoint p) j a) = p i a := by
  sorry

theorem quadratic_gap {A I : Type} [Fintype A] [Fintype I] [Nonempty I]
    (p : I → A → ℝ) (hp : ∀ i, simplex (p i)) (i : I) :
    localJensen dotSquare (lowerPoint p) (p i) - dotSquare (p i) =
      (radius (lowerPoint p))^2 - dotSquare (fun a => p i a - lowerPoint p a) := by
  sorry

theorem nested_envelope {A I J : Type} [Fintype A] [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J]
    (p : I → A → ℝ) (hp : ∀ i, simplex (p i)) (indices : J → I)
    (g : (A → ℝ) → ℝ) (hg : ConvexOn ℝ {z | simplex z} g) (j : J) :
    localJensen g (lowerPoint fun j => p (indices j)) (p (indices j)) ≤
      localJensen g (lowerPoint p) (p (indices j)) := by
  sorry

theorem budgeted_pruning_options (cells : ℕ → Cell) (B H root : ℕ) :
    budgetOptions cells B H root = capped B (pruningOptions cells H root) := by
  sorry

theorem local_occupied_cell_bound {A I : Type} [Fintype A] [Fintype I] [Nonempty I]
    (p : I → A → ℝ) (hp : ∀ i, simplex (p i)) (i : I)
    (width : ℝ) (hw : 0 ≤ width)
    (hspan : ∀ i j a, |p i a - p j a| ≤ width) :
    localJensen dotSquare (lowerPoint p) (p i) - dotSquare (p i) ≤
      ((Fintype.card A : ℝ) * width)^2 := by
  sorry

theorem chord_cost_monge {I : Type} [Fintype I]
    (g : ℝ → ℝ) (hg : ConvexOn ℝ (Set.Icc 0 1) g)
    (hcontinuous : ContinuousOn g (Set.Icc 0 1))
    (p w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (a a' b b' : ℝ) (ha : 0 ≤ a) (haa : a ≤ a') (hab : a' ≤ b)
    (hbb : b ≤ b') (hb : b' ≤ 1) :
    intervalCost g p w a b + intervalCost g p w a' b' ≤
      intervalCost g p w a b' + intervalCost g p w a' b := by
  sorry

theorem breakpoint_can_be_essential :
    let p : Fin 4 → ℝ := fun i => if i.val = 0 then 0 else if i.val = 1 then 1/4
      else if i.val = 2 then 3/4 else 1
    let w : Fin 4 → ℝ := fun _ => 1/4
    intervalCost absoluteLoss p w 0 (1/2) + intervalCost absoluteLoss p w (1/2) 1 = 0 ∧
      0 < intervalCost absoluteLoss p w 0 (1/4) + intervalCost absoluteLoss p w (1/4) 1 ∧
      0 < intervalCost absoluteLoss p w 0 (3/4) + intervalCost absoluteLoss p w (3/4) 1 := by
  sorry

end AdaptiveSurveyChallenge

import TwilightScore.Challenge

namespace TwilightScoreChallenge

open TwilightScore
open scoped BigOperators

theorem expected_score_decomposition {P : ℕ} (scenarios : List (Scenario P))
    (A : Prediction P) (lambda : ℚ) :
    (scenarios.map (fun R => R.probability *
      (developer R A + lambda * modeler R A))).sum =
    ∑ p, utility lambda (devMoment scenarios p) (modMoment scenarios p) (A p) := by
  sorry

theorem pairwise_optima_dominate {P : ℕ} (scenarios : List (Scenario P))
    (A B : Prediction P) (lambda : ℚ) (best : ∀ p,
      utility lambda (devMoment scenarios p) (modMoment scenarios p) (B p) ≤
      utility lambda (devMoment scenarios p) (modMoment scenarios p) (A p)) :
    (scenarios.map (fun R => R.probability *
      (developer R B + lambda * modeler R B))).sum ≤
    (scenarios.map (fun R => R.probability *
      (developer R A + lambda * modeler R A))).sum := by
  sorry

theorem ranked_end_recurrence (E : Finset Edge) (w : Moments) (k : ℕ)
    (positive : 0 < k) (e : Edge) (eligible : e ∈ E) :
    bestEnd E w (k+1) e = (w e : WithBot ℚ) +
      (predecessors E e).sup (fun f => bestEnd E w k f) := by
  sorry

theorem proportional_moments (A : Finset Edge) (a b : Moments)
    (lambda radius : ℚ) (prop : ∀ e ∈ A, b e = radius * a e) :
    utility lambda a b A =
      (1 + lambda * share A.card * radius) * (∑ e ∈ A, a e) := by
  sorry

theorem box_gain_exact (E A B : Finset Edge) (hA : A ⊆ E) (hB : B ⊆ E)
    (X Y : Edge → Interval) (intervals : ∀ e, (X e).Valid ∧ (Y e).Valid)
    (lambda : ℚ) (hl : 0 ≤ lambda) :
    (∀ a b, inBox X a → inBox Y b →
      lowerGain E X Y lambda B A ≤ utility lambda a b A - utility lambda a b B) ∧
    ∃ a b, inBox X a ∧ inBox Y b ∧
      lowerGain E X Y lambda B A = utility lambda a b A - utility lambda a b B := by
  sorry

theorem robust_weight_identity (E A B : Finset Edge) (hA : A ⊆ E) (hB : B ⊆ E)
    (X Y : Edge → Interval) (lambda : ℚ) :
    lowerGain E X Y lambda B A = constant X Y lambda B +
      (∑ e ∈ A, robustWeight X Y lambda B A.card e) := by
  sorry

theorem maximin_preserves_baseline (E A B : Finset Edge) (hA : A ⊆ E) (hB : B ⊆ E)
    (X Y : Edge → Interval) (intervals : ∀ e, (X e).Valid ∧ (Y e).Valid)
    (lambda : ℚ) (hl : 0 ≤ lambda)
    (best : lowerGain E X Y lambda B B ≤ lowerGain E X Y lambda B A)
    (a b : Moments) (ha : inBox X a) (hb : inBox Y b) :
    utility lambda a b B ≤ utility lambda a b A := by
  sorry

theorem no_simultaneous_maximizer :
    let E : Finset Edge := {(0,0),(1,1)}
    let w : Moments := fun e => if e = (0,0) then (3:ℚ)/4 else 1/4
    ¬ ∃ A : Finset Edge, A ⊆ E ∧
      (∑ e ∈ A, w e) ≥ 1 ∧ share A.card * (∑ e ∈ A, w e) ≥ 3/4 := by
  sorry

end TwilightScoreChallenge

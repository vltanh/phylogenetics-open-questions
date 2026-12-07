import BHVLastPassage.Model

open Filter MeasureTheory
open scoped BigOperators Topology

namespace BHVLastPassageDraft

theorem fold_signs (radius : ℝ) (initial tested : Fin 3) :
    fold (fun j => if j = initial then radius else 0) tested =
      if tested = initial then radius else -radius := by
  sorry

theorem positive_fold_excludes_face_minimum (loss : ℝ → ℝ) (score : ℝ)
    (normalDerivative : HasDerivWithinAt loss (-2*score) (Set.Ici 0) 0)
    (minimum : ∀ t, 0 ≤ t → loss 0 ≤ loss t) :
    score ≤ 0 := by
  sorry

theorem nonpositive_fold_excludes_refinement (loss : ℝ → ℝ) (score radius : ℝ)
    (rayBound : ∀ t, 0 ≤ t → loss 0 - 2*score*t + t^2 ≤ loss t)
    (radiusPositive : 0 < radius) (rayMinimum : loss radius ≤ loss 0) :
    0 < score := by
  sorry

theorem eventual_local_identity {Ω : Type*}
    (safe resolved crossed : Ω → ℕ → Prop)
    (localIdentity : ∀ sample m, safe sample m → (resolved sample m ↔ crossed sample m))
    (sample : Ω) (eventuallySafe : ∃ n, ∀ m ≥ n, safe sample m) :
    ∃ n, ∀ m ≥ n, resolved sample m ↔ crossed sample m := by
  sorry

theorem future_disagreement_only_if_nonlocal {Ω : Type*}
    (safe resolved crossed : Ω → ℕ → Prop)
    (localIdentity : ∀ sample m, safe sample m → (resolved sample m ↔ crossed sample m))
    (n : ℕ) :
    ((futureEvent resolved n \ futureEvent crossed n) ∪
      (futureEvent crossed n \ futureEvent resolved n)) ⊆
        futureEvent (fun sample m => ¬ safe sample m) n := by
  sorry

theorem absolute_probability_discrepancy {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A B failure : Set Ω)
    (measA : MeasurableSet A) (measB : MeasurableSet B) (measFailure : MeasurableSet failure)
    (localization : (A \ B) ∪ (B \ A) ⊆ failure) :
    |(μ A).toReal-(μ B).toReal| ≤ (μ failure).toReal := by
  sorry

theorem geometric_tail_sum (beta : ℝ) (positive : 0 < beta) (n : ℕ) :
    (∑' i : ℕ, Real.exp (-beta*((n+i : ℕ) : ℝ))) =
      Real.exp (-beta*n)/(1-Real.exp (-beta)) := by
  sorry

theorem strict_transfer_of_exponential_bounds (alpha beta : ℝ) (fast : alpha < beta) :
    Tendsto (fun n : ℕ => Real.sqrt n * Real.exp (-(beta-alpha)*n)) atTop (𝓝 0) := by
  sorry

theorem four_leaf_counterexample_bounds :
    ((1:ℚ)/100)*12 < 10 ∧ (108:ℚ)/209 < 1 ∧ 3*((1:ℚ)/2)^3 < 1 := by
  sorry

theorem four_leaf_rate_separation :
    (40 / 100000 : ℝ) * Real.log 40 < 0.002 ∧
    (0.002 : ℝ) < -Real.log 0.9875 ∧
    (0.002 : ℝ) < (1 / 10) * (1 - 1 / 100000) / 2 := by
  sorry

end BHVLastPassageDraft

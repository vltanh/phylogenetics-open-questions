import FixedTaxonLikelihood.Defs

noncomputable section

open scoped BigOperators
open FixedTaxonLikelihood

namespace FixedTaxonLikelihoodChallenge

theorem cleared_log_derivative {d m : ℕ} (p : Factors d m) (c : Counts m)
    (x : Parameters d) (i : Fin d) (positive : ∀ s, 0 < probability p x s) :
    HasDerivAt (fun t => logLikelihood p c (Function.update x i t))
      (cleared p c x i / (∏ s, probability p x s)) (x i) := by
  sorry

theorem cube_maximum_stationary {d m : ℕ} (p : Factors d m) (c : Counts m)
    (observed : ∀ s, 0 < c s)
    (nonnegative : ∀ x ∈ cube d, ∀ s, 0 ≤ probability p x s)
    (x₀ : Parameters d) (hx₀ : x₀ ∈ cube d)
    (positive : ∀ s, 0 < probability p x₀ s)
    (x : Parameters d) (hx : x ∈ cube d)
    (best : ∀ y ∈ cube d, likelihood p c y ≤ likelihood p c x) :
    ∃ tag, x ∈ stationary p c tag := by
  sorry

theorem samples_capture_finite_attainment {d m : ℕ} (p : Factors d m) (c : Counts m)
    (x : Parameters d) (hx : x ∈ cube d)
    (best : ∀ y ∈ cube d, likelihood p c y ≤ likelihood p c x)
    (samples : (Fin d → Coord) → Finset (Parameters d))
    (inStationary : ∀ tag y, y ∈ samples tag → y ∈ stationary p c tag)
    (maxStationary : ∀ y ∈ cube d, likelihood p c y = likelihood p c x →
      ∃ tag, y ∈ stationary p c tag)
    (sampleScores : ∀ tag y, y ∈ stationary p c tag →
      ∃ z ∈ samples tag, likelihood p c z = likelihood p c y) :
    (∃ y ∈ cube d, (∀ i, 0 < y i) ∧ likelihood p c y = likelihood p c x) ↔
      ∃ tag z, z ∈ samples tag ∧ (∀ i, tag i ≠ .lower) ∧
        likelihood p c z = likelihood p c x := by
  sorry

end FixedTaxonLikelihoodChallenge

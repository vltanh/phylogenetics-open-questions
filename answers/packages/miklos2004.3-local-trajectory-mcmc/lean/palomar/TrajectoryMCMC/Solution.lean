import TrajectoryMCMC.Defs

open scoped BigOperators

namespace TrajectoryMCMC

theorem longRate_detailedBalance
    {μ r γ : ℝ} (hμ : 0 < μ) (hr : r ∈ Set.Ioo 0 1) (hγ : γ ∈ Set.Ioo 0 1)
    (flanks : Bool) {n m : ℕ} {e : Event} (hvalid : nextLength n e = some m) :
    lengthPrior γ n * longRate μ r γ flanks n e =
      lengthPrior γ m * longRate μ r γ flanks m (inverse e) := by
  sorry

theorem bridge_normalized_and_positive
    (M : RateLaw) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) (a z : ℕ) :
    HasSum (bridgeMass M ρ a z) 1 ∧
      ∀ path : Path, endLength a path = some z → 0 < bridgeMass M ρ a z path := by
  sorry

theorem collapsed_letter_factors
    {n q : ℕ} (M : TreeModel n q) (observed : Vertices n → Word q)
    (v : Vertices n) (hv : v ∈ internal M) (s : State n q) (hs : valid M observed s)
    (x : Fin (s.word v).length → Letters q) :
    posteriorWeight M observed (withWord s v (List.ofFn x)) / collapsed M observed v s =
      ∏ j, siteFactor M v s j.val (x j) / (∑ a, siteFactor M v s j.val a) := by
  sorry

theorem star_reversible
    {n q : ℕ} (M : TreeModel n q) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1)
    (observed : Vertices n → Word q)
    (lengthMass : (Vertices n → Word q) → Vertices n → ℕ → ℝ)
    (hMass : PositiveLengthLaw lengthMass)
    (v : Vertices n) (hv : v ∈ internal M)
    (s t : State n q) (hs : valid M observed s) (ht : valid M observed t) :
    HasSum (starKernel M ρ observed lengthMass v s) 1 ∧
    posteriorWeight M observed s * starKernel M ρ observed lengthMass v s t =
      posteriorWeight M observed t * starKernel M ρ observed lengthMass v t s := by
  sorry

theorem star_reaches_every_valid_state
    {n q : ℕ} (M : TreeModel n q) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1)
    (observed : Vertices n → Word q)
    (lengthMass : (Vertices n → Word q) → Vertices n → ℕ → ℝ)
    (hMass : PositiveLengthLaw lengthMass)
    (s t : State n q) (hs : valid M observed s) (ht : valid M observed t) :
    Relation.ReflTransGen
      (fun x y => valid M observed x ∧ valid M observed y ∧
         ∃ v ∈ internal M, 0 < starKernel M ρ observed lengthMass v x y) s t ∧
    (∀ v ∈ internal M, 0 < starKernel M ρ observed lengthMass v s s) := by
  sorry

theorem timeIntegral_positive_series
    (ζ : List ℝ) (hζ : ζ ≠ []) {B t : ℝ} (ht : 0 ≤ t)
    (hB : ∀ x ∈ ζ, 0 ≤ x ∧ x ≤ B) :
    HasSum
      (fun m => (Real.exp (-B*t) * t ^ (ζ.length-1) / ((ζ.length-1).factorial : ℝ)) *
        seriesTerm ζ B t m)
      (timeIntegral t ζ) := by
  sorry

theorem trajectory_series_tail
    (ζ : List ℝ) (hζ : ζ ≠ []) {B t x : ℝ} (ht : 0 ≤ t)
    (hB : ∀ y ∈ ζ, 0 ≤ y ∧ y ≤ B ∧ (B-y)*t ≤ x)
    (hx : 0 ≤ x) (M : ℕ) (hM : x < (M : ℝ)+2) :
    (∑' k : ℕ, seriesTerm ζ B t (M + 1 + k)) ≤
      x ^ (M + 1) / ((M + 1).factorial : ℝ) / (1 - x / ((M : ℝ) + 2)) := by
  sorry

end TrajectoryMCMC

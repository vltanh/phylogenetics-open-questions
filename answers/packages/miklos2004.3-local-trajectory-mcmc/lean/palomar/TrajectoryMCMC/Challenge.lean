module
public import TrajectoryMCMC.Defs

@[expose] public section

open scoped BigOperators
open MeasureTheory Finset

namespace TrajectoryMCMC

theorem longRate_detailedBalance
    {μ r γ : ℝ} (_hμ : 0 < μ) (_hr : r ∈ Set.Ioo 0 1) (_hγ : γ ∈ Set.Ioo 0 1)
    (flanks : Bool) {n m : ℕ} {e : Event} (hvalid : nextLength n e = some m) :
    lengthPrior γ n * longRate μ r γ flanks n e =
      lengthPrior γ m * longRate μ r γ flanks m (inverse e) := by
  sorry

theorem normalized_length_prior {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) :
    HasSum (lengthPrior γ) 1 := by
  sorry

theorem embedded_jump_normalizes (M : RateLaw) (n : ℕ) :
    HasSum (fun e => M.eventRate n e / M.exitRate n) 1 := by
  sorry

theorem bridge_positive
    (M : RateLaw) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) (a z : ℕ)
    (path : Path) (h : endLength a path = some z) :
    0 < bridgeMass M ρ a z path := by
  sorry

theorem adjustment_sites (a z : ℕ) (unequal : a ≠ z) :
    Nonempty (Fin (min a z + 1) ≃ {e : Event // nextLength a e = some z}) := by
  sorry

theorem owner_length (start : ℕ) (path : Path) :
    (owners start path).map List.length = endLength start path := by
  sorry

theorem independent_site_conditional {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I]
    (factor : I → A → ℝ) (outside : ℝ)
    (outside_positive : 0 < outside) (_normalizers : ∀ i, 0 < ∑ a, factor i a) (x : I → A) :
    (outside * ∏ i, factor i (x i)) /
      (∑ y : I → A, outside * ∏ i, factor i (y i)) =
        ∏ i, factor i (x i) / (∑ a, factor i a) := by
  sorry

theorem star_balance_of_positive_marginals
    {n q : ℕ} (M : TreeModel n q) (ρ : ℝ) (observed : Vertices n → Word q)
    (lengthMass : (Vertices n → Word q) → Vertices n → ℕ → ℝ)
    (v : Vertices n) (s t : State n q)
    (hS : 0 < collapsed M observed v (canonical s v))
    (hT : 0 < collapsed M observed v (canonical t v)) :
    posteriorWeight M observed s * starKernel M ρ observed lengthMass v s t =
      posteriorWeight M observed t * starKernel M ρ observed lengthMass v t s := by
  sorry

theorem acceptance_certificate (oldLo oldHi newLo newHi old new uLo uHi u : ℝ)
    (old_nonneg : 0 ≤ oldLo) (uniform_nonneg : 0 ≤ uLo)
    (old_interval : oldLo ≤ old ∧ old ≤ oldHi)
    (new_interval : newLo ≤ new ∧ new ≤ newHi)
    (uniform_interval : uLo ≤ u ∧ u ≤ uHi) :
    (uHi * oldHi ≤ newLo → u * old ≤ new) ∧
      (newHi < uLo * oldLo → new < u * old) := by
  sorry

theorem exponential_tail_bound (x : ℝ) (M : ℕ) (hx : 0 ≤ x)
    (small : x < (M : ℝ) + 2) :
    (∑' k : ℕ, x ^ (M + 1 + k) / ((M + 1 + k).factorial : ℝ)) ≤
      x ^ (M + 1) / ((M + 1).factorial : ℝ) / (1 - x / ((M : ℝ) + 2)) := by
  sorry

end TrajectoryMCMC

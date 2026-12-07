module

public import ComponentHistories.Defs

public section

open scoped BigOperators
open ComponentHistories

namespace ComponentHistoriesChallenge

/-- The partial fractions form satisfies the forward equation for one ordered path. -/
theorem edge_path_forward (p q : ℕ) (hq : 1 ≤ q) (hp : q < p) (time : ℝ) :
    HasDerivAt (edgePathWeight p q)
      (edgePathWeight p (q + 1) time - pairRate q * edgePathWeight p q time) time := by
  sorry

/-- Exactly one parent is chosen for each independently routed entering block. -/
theorem normalized_reticulation_split {B : Type*} [DecidableEq B]
    (liveBlocks : Finset B) (g : ℝ) (_h0 : 0 ≤ g) (_h1 : g ≤ 1) :
    (∑ selected ∈ liveBlocks.powerset, splitWeight g liveBlocks.card selected.card) = 1 := by
  sorry

/-- Jointly condition on the same configuration on both sides of a glued port. -/
theorem glue_then_integrate {X A B R : Type*}
    [Fintype X] [Fintype A] [Fintype B] [CommSemiring R]
    (left : X → A → R) (right : X → B → R) :
    (∑ x : X, (∑ a : A, left x a) * (∑ b : B, right x b)) =
      ∑ outcome : X × A × B, left outcome.1 outcome.2.1 * right outcome.1 outcome.2.2 := by
  sorry

/-- A coefficient collects the masses of exactly the outcomes with the given markers. -/
theorem coefficient_of_history {Outcome Tag : Type*} [DecidableEq Tag]
    (outcomes : Finset Outcome) (marks : Outcome → Tag →₀ ℕ)
    (weight : Outcome → ℝ) (wanted : Tag →₀ ℕ) :
    (∑ o ∈ outcomes, MvPolynomial.monomial (marks o) (weight o)).coeff wanted =
      ∑ o ∈ outcomes.filter (fun o => marks o = wanted), weight o := by
  sorry

end ComponentHistoriesChallenge

import ParsimonyMatching.Defs

open scoped BigOperators
open ParsimonyMatching

namespace ParsimonyMatchingChallenge

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Lemma 1, phrased using nontrivial split systems of binary phylogenies. -/
theorem split_lift (required : Finset (Finset X)) (y : Finset X)
    («partial» : Finset (Finset ↥y)) (hy : 3 ≤ y.card)
    (hp : binarySystem «partial») (hc : compatibleFamily required)
    (hs : ∀ s ∈ required, nontrivial s) :
    (∃ full, feasible required y «partial» full) ↔
      (∀ s ∈ required, projectionValid y «partial» s) := by
  sorry

/-- Theorem 2, including realization of the maximizing cherries. -/
theorem exact_matching_bound (weight : Finset X → ℚ)
    (edges required : Finset (Finset X))
    (y : Finset X) («partial» : Finset (Finset ↥y))
    (hx : 5 ≤ Fintype.card X) (hy : 3 ≤ y.card)
    (hedge : ∀ p ∈ edges, p.card = 2 ∧ 0 < weight p)
    (hfeasible : ∃ full, feasible required y «partial» full) :
    ∃ matching full,
      matching ⊆ allowed edges required y «partial» ∧ isMatching matching ∧
      (∀ m, m ⊆ allowed edges required y «partial» → isMatching m →
        weightOf weight m ≤ weightOf weight matching) ∧
      feasible required y «partial» full ∧
      (∀ p ∈ matching, displays full p) ∧
      doubletonCost weight edges full = 2 * weightOf weight edges - weightOf weight matching ∧
      ∀ candidate, feasible required y «partial» candidate →
        doubletonCost weight edges full ≤ doubletonCost weight edges candidate := by
  sorry

/-- Equation (2), combining a matching bound and independently certified residual sites. -/
theorem mixed_score_bound {Site : Type} [DecidableEq Site]
    (sites : Finset Site) (score lower weight : Site → ℚ)
    (doubletons savings feasibleSaving : ℚ)
    (hw : ∀ j ∈ sites, 0 ≤ weight j)
    (hl : ∀ j ∈ sites, lower j ≤ score j)
    (hm : feasibleSaving ≤ savings) :
    2 * doubletons - savings + ∑ j ∈ sites, weight j * lower j ≤
      2 * doubletons - feasibleSaving + ∑ j ∈ sites, weight j * score j := by
  sorry

/-- Equation (3), an independently checkable rational matching dual certificate. -/
theorem dual_upper_bound (matching oddSets : Finset (Finset X))
    (weight : Finset X → ℚ) (y : X → ℚ) (z : Finset X → ℚ)
    (hm : isMatching matching) (hy : ∀ x, 0 ≤ y x)
    (hz : ∀ b ∈ oddSets, 0 ≤ z b) (ho : ∀ b ∈ oddSets, Odd b.card)
    (hcover : ∀ p ∈ matching,
      weight p ≤ (∑ x ∈ p, y x) + ∑ b ∈ oddSets, if p ⊆ b then z b else 0) :
    weightOf weight matching ≤ matchingDualCost y oddSets z := by
  sorry

/-- Section 3, gap above a feasible incumbent and forcing a residual split. -/
theorem incumbent_forces_split (U L weight score : ℚ) (displayed : Prop)
    (hscore : score ≤ U) (hforce : U < L + weight)
    (hpenalty : ¬ displayed → L + weight ≤ score) :
    displayed := by
  sorry

/-- Proposition 3, each changed edge contributes twice to the indicator sum. -/
theorem indicator_edge_identity {State : Type} [Fintype State] [DecidableEq State]
    (a b : State) :
    (∑ x : State, (if (a = x ↔ b = x) then (0 : ℚ) else 1)) =
      if a = b then 0 else 2 := by
  sorry

/-- Proposition 3, comparison with the binary minima over all recoding extensions. -/
theorem indicator_score_bound {State : Type} [Fintype State]
    (original : ℚ) (binaryOpt induced : State → ℚ)
    (hmin : ∀ a, binaryOpt a ≤ induced a) (hcost : (∑ a, induced a) = 2 * original) :
    (∑ a, binaryOpt a) / 2 ≤ original := by
  sorry

/-- Theorem 4, upper bound on the certificate using bounded-sized site sets. -/
theorem fractional_panel_upper (panels : Finset (Finset X))
    (k : ℕ) (weight : Finset X → ℚ) (hk : 1 ≤ k)
    (hs : ∀ p ∈ panels, 1 ≤ p.card ∧ p.card ≤ k)
    (hw : ∀ p ∈ panels, 0 ≤ weight p)
    (hc : ∀ x : X, (∑ p ∈ panels, if x ∈ p then weight p else 0) ≤ 1) :
    (Fintype.card X : ℚ) + ∑ p ∈ panels, weight p * ((p.card : ℚ) - 1) ≤
      2 * (Fintype.card X : ℚ) - (Fintype.card X : ℚ) / k := by
  sorry

/-- Theorem 4, the uniform family of k-subsets attains the certificate. -/
theorem fractional_panel_attainment (k : ℕ) (hk : 1 ≤ k)
    (hn : k ≤ Fintype.card X) :
    let panels := (Finset.univ : Finset X).powersetCard k
    let weight : ℚ := 1 / (Nat.choose (Fintype.card X - 1) (k - 1) : ℚ)
    (∀ x : X, (∑ p ∈ panels, if x ∈ p then weight else 0) ≤ 1) ∧
      (Fintype.card X : ℚ) + ∑ p ∈ panels, weight * ((p.card : ℚ) - 1) =
        2 * (Fintype.card X : ℚ) - (Fintype.card X : ℚ) / k := by
  sorry

end ParsimonyMatchingChallenge

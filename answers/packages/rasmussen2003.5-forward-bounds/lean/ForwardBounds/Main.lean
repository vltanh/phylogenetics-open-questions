import ForwardBounds.Defs

open scoped BigOperators

namespace ForwardBounds

variable {V A : Type*} [Fintype V] [Nonempty V] [Fintype A]

/-- Eq. (5) and the product give the same weak order on positive scores. -/
theorem log_odds_order
    (M M' : Profile V A) (null : List A → ℝ) (words : List (List A))
    (hne : words ≠ [])
    (hnull : ∀ w ∈ words, 0 < null w)
    (hf : ∀ w ∈ words, 0 < likelihood M w)
    (hf' : ∀ w ∈ words, 0 < likelihood M' w) :
    meanLogOdds M null words ≤ meanLogOdds M' null words ↔
      score M words ≤ score M' words := by
  sorry

/-- The two substochastic Forward inequalities used in Theorem 1. -/
theorem prefix_and_terminal_bounds (M : Profile V A) (w : List A) (a : A) :
    0 ≤ prefixMass M w ∧
      prefixMass M (w ++ [a]) ≤ emissionCap M a * prefixMass M w ∧
      0 ≤ likelihood M w ∧ likelihood M w ≤ prefixMass M w := by
  sorry

/-- The first stage bounds the score even when some relevant mass vanishes. -/
theorem initial_bound (M : Profile V A) (words : List (List A)) :
    0 ≤ score M words ∧ score M words ≤ compositionBound M words := by
  sorry

/-- With positive denominators each refined bound is safe and monotonically tightens. -/
theorem refinement (M : Profile V A) [DecidableEq A] (words : List (List A))
    (hpos : positivePrefixes M words) (seen more : Finset (Factor A))
    (hincl : seen ⊆ more) :
    bound M words ∅ = compositionBound M words ∧
      score M words ≤ bound M words more ∧ bound M words more ≤ bound M words seen ∧
      bound M words (allFactors words).toFinset = score M words := by
  sorry

/-- Refinement at one key uses a power equal to the number of occurrences in the trie. -/
theorem one_update (M : Profile V A) [DecidableEq A] (words : List (List A))
    (seen : Finset (Factor A)) (k : Factor A) (hk : k ∉ seen)
    (hcoarse : 0 < coarseFactor M k) :
    bound M words (insert k seen) = bound M words seen *
      (exactFactor M k / coarseFactor M k) ^ (allFactors words).count k := by
  sorry

/-- A zero reached prefix or terminal makes the complete score zero. -/
theorem zero_certificate (M : Profile V A) (words : List (List A))
    (w p : List A) (hw : w ∈ words) (hp : ∃ suffix, p ++ suffix = w)
    (hz : prefixMass M p = 0 ∨ likelihood M w = 0) :
    score M words = 0 := by
  sorry

/-- A strict bound rejection preserves the decision, including arbitrary fixed ties. -/
theorem certified_decision (candidate upper incumbent : ℝ) (ties : Bool)
    (hsafe : candidate ≤ upper) :
    certDecision candidate upper incumbent ties = exactDecision candidate incumbent ties := by
  sorry

/-- Theorem 2, using a common state update for best selection, movement and breeding. -/
theorem same_search_trace {S R I : Type*} (update : S → (I → Bool) → R → S)
    (draws : ℕ → R) (candidate upper incumbent : S → I → ℝ) (ties : S → I → Bool)
    (hsafe : ∀ s i, candidate s i ≤ upper s i) (s : S) (n : ℕ) :
    trace update draws (fun q i => certDecision (candidate q i) (upper q i)
      (incumbent q i) (ties q i)) s n =
    trace update draws (fun q i => exactDecision (candidate q i)
      (incumbent q i) (ties q i)) s n := by
  sorry

/-- The displayed fixed-length comparison workload is rejected at the initial bound. -/
theorem composition_rejects_family (M : Profile V A) (a : A) (L : ℕ)
    (hL : 1 ≤ L) (hcap : emissionCap M a ≤ (1 : ℝ) / 4) :
    compositionBound M [List.replicate L a] < ((3 : ℝ) / 4) ^ L := by
  sorry

end ForwardBounds

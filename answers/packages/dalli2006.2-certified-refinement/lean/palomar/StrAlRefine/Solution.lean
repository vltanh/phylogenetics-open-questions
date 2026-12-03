import StrAlRefine.Defs

set_option autoImplicit false

namespace StrAlRefineChallenge

open StrAlRefine

/-- Increasing suffix length only tightens the interval for a gap-opening indicator. -/
theorem monotoneOpening (history : List Observation) (move : Move) (k : ℕ) :
    (openingBounds history move k).1 ≤ (openingBounds history move (k+1)).1 ∧
    (openingBounds history move (k+1)).1 ≤ needsOpen history move ∧
    needsOpen history move ≤ (openingBounds history move (k+1)).2 ∧
    (openingBounds history move (k+1)).2 ≤ (openingBounds history move k).2 := by
  sorry

/-- Prefix coordinates and the suffix moves suffice for the finite-history cost bounds. -/
theorem commonSuffixState (L R : List Bool) (p q : List Move) (k : ℕ)
    (hl : leftCount p = leftCount q) (hr : rightCount p = rightCount q)
    (hleft : leftCount p ≤ L.length) (hright : rightCount p ≤ R.length)
    (same : suffix p k = suffix q k) (move : Move) :
    openingBounds (observe L R p) move k = openingBounds (observe L R q) move k := by
  sorry

/-- One more move than the total trailing gap length always resolves a relevant pair. -/
theorem sufficientDepth (L R : List Bool) (path : List Move)
    (hp : complete L R path) (move : Move) (k : ℕ)
    (hk : trailingGap L + trailingGap R < k) :
    openingBounds (observe L R path) move k =
      (needsOpen (observe L R path) move, needsOpen (observe L R path) move) := by
  sorry

/-- When both rows have been seen, this history depth is sharp over prefixes. -/
theorem necessaryHistory (L R : List Bool) (hl : true ∈ L) (hr : true ∈ R)
    (k : ℕ) (hk : k ≤ trailingGap L + trailingGap R)
    (move : Move) (hmove : move ≠ .both) :
    ∃ p q : List Move, complete L R p ∧ complete L R q ∧ suffix p k = suffix q k ∧
      needsOpen (observe L R p) move ≠ needsOpen (observe L R q) move := by
  sorry

/-- Per-path bounds follow by charging no unknown or every unknown opening. -/
theorem scoreSandwich {n : ℕ} (base : ℝ) (e : Fin n → Event) (k : ℕ)
    (hnonneg : ∀ i, 0 ≤ (e i).weight) :
    lowScore base e k ≤ lowScore base e (k+1) ∧
    lowScore base e (k+1) ≤ trueScore base e ∧
    trueScore base e ≤ highScore base e (k+1) ∧
    highScore base e (k+1) ≤ highScore base e k := by
  sorry

/-- A certified relaxed optimum bounds every improvement over the incumbent. -/
theorem boundedGain {P : Type} (score optimistic : P → ℝ) (incumbent winner : P)
    (hupper : ∀ path, score path ≤ optimistic path)
    (hwin : ∀ path, optimistic path ≤ optimistic winner) :
    ∀ path, score path - score incumbent ≤ optimistic winner - score incumbent := by
  sorry

/-- A strict score increase cannot run forever on a finite alignment space. -/
theorem strictTermination {P : Type} [Finite P] (score : P → ℝ) :
    ¬ ∃ chain : ℕ → P, ∀ t, score (chain t) < score (chain (t+1)) := by
  sorry

end StrAlRefineChallenge

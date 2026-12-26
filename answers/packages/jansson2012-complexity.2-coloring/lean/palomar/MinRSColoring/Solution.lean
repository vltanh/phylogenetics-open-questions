import MinRSColoring.Defs

set_option autoImplicit false

open scoped BigOperators

namespace MinRSColoringChallenge

open MinRSColoring
noncomputable section
open Classical

/-- Every non-singleton root Aho block has a proper least cluster. -/
theorem rootBlockContainer {α : Type} [DecidableEq α] (L : Finset α) (R : Finset (Triple α))
    (H : Family α) (hR : ValidInput L R) (hH : Hierarchy L H) (hD : Displays H R)
    (A : Finset α) (hA : A ∈ Blocks L R) :
    ∃ C, LeastContainer H A C ∧ C ⊂ L := by
  sorry

/-- Theorem 1, connected cross-witnesses force different block containers. -/
theorem connectedWitnessForcesDifference {α : Type} [DecidableEq α]
    (L : Finset α) (R : Finset (Triple α)) (H : Family α)
    (hR : ValidInput L R) (hH : Hierarchy L H) (hD : Displays H R)
    (A B C D : Finset α) (hA : A ∈ Blocks L R) (hB : B ∈ Blocks L R)
    (hC : LeastContainer H A C) (hD' : LeastContainer H B D)
    (hconflict : ConnectedConflict R A B) : C ≠ D := by
  sorry

/-- Theorem 1, the root witness graph gives an unrestricted lower bound. -/
theorem connectedChromaticLower {α : Type} [DecidableEq α]
    (L : Finset α) (R : Finset (Triple α)) (H : Family α)
    (hR : ValidInput L R) (hH : Hierarchy L H) (hD : Displays H R) :
    1 + Chromatic (Blocks L R) (ConnectedConflict R) ≤ H.card := by
  sorry

/-- Theorem 1, an ordinary coloring constructs an optimum among height-two trees. -/
theorem flatHeightTwo {α : Type} [DecidableEq α] (L : Finset α) (R : Finset (Triple α))
    (hL : 2 ≤ L.card) (hR : ValidInput L R) (hflat : Flat L R) (k : ℕ) :
    Colorable (Blocks L R) (AnyConflict R) k ↔
      ∃ H : Family α, Hierarchy L H ∧ Displays H R ∧ HeightTwo L H ∧ H.card ≤ k+1 := by
  sorry

/-- Corollary 2, matching root chromatic numbers certify an unrestricted optimum. -/
theorem chromaticSandwichExact {α : Type} [DecidableEq α]
    (L : Finset α) (R : Finset (Triple α)) (hL : 2 ≤ L.card)
    (hR : ValidInput L R) (hflat : Flat L R)
    (hequal : Chromatic (Blocks L R) (ConnectedConflict R) =
              Chromatic (Blocks L R) (AnyConflict R)) :
    ∃ H : Family α, Hierarchy L H ∧ Displays H R ∧
      H.card = 1 + Chromatic (Blocks L R) (AnyConflict R) ∧
      ∀ D : Family α, Hierarchy L D → Displays D R → H.card ≤ D.card := by
  sorry

/-- Theorem 3, a fixed coloring can be checked by grouped-triplet expansion. -/
theorem fixedColorCompletion {α : Type} [DecidableEq α] (L : Finset α)
    (R : Finset (Triple α)) (hL : 2 ≤ L.card) (hR : ValidInput L R)
    (k : ℕ) (color : PairDomain R → Fin k)
    (hconsistent : ∀ j, Disjoint (Positives L color j) (Negatives L color j)) :
    Completion L color ↔
      ∃ H : Family α, Hierarchy L H ∧ Displays H (GroupExpansion L color) := by
  sorry

/-- Theorem 3, unrestricted MinRS is coloring with a simultaneous completion test. -/
theorem colorAndComplete {α : Type} [DecidableEq α] (L : Finset α)
    (R : Finset (Triple α)) (hL : 2 ≤ L.card) (hR : ValidInput L R) (k : ℕ) :
    (∃ H : Family α, Hierarchy L H ∧ Displays H R ∧ H.card ≤ k+1) ↔
    ∃ color : PairDomain R → Fin k,
      ProperColoring (ClosePairs R) (PairConflict R) color ∧ Completion L color := by
  sorry

/-- The seven-leaf direct conflict graph has two colors, and MinRS requires four nodes. -/
theorem sevenLeafGap :
    Chromatic (ClosePairs SevenTriples) (PairConflict SevenTriples) = 2 ∧
    (∃ H : Family ℕ, Hierarchy (Finset.range 7) H ∧ Displays H SevenTriples ∧ H.card = 4) ∧
    ∀ H : Family ℕ, Hierarchy (Finset.range 7) H → Displays H SevenTriples → 4 ≤ H.card := by
  sorry

/-- The flat gap family has a k-color height-two bound and unrestricted optimum three. -/
theorem flatGap (k : ℕ) (hk : 2 ≤ k) :
    let L := Finset.range (3*k+1)
    let R := FlatGapTriples k
    Flat L R ∧ Chromatic (Blocks L R) (AnyConflict R) = k ∧
      (∃ H : Family ℕ, Hierarchy L H ∧ Displays H R ∧ H.card = 3) ∧
      ∀ H : Family ℕ, Hierarchy L H → Displays H R → 3 ≤ H.card := by
  sorry

end
end MinRSColoringChallenge

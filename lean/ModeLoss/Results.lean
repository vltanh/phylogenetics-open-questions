module
public import ModeLoss.Defs
public section

namespace ModeLoss
open scoped BigOperators

/-- Theorem 1, including the zero-cost degenerate ordinary block. -/
theorem lossCriterion {Y U : Type*} [Fintype Y] [Fintype U] [DecidableEq Y]
    (hY : 2 ≤ Fintype.card Y) (L : Sum Y U → Y → ℝ) :
    Preserves L ↔ BlockBudget L := by
  sorry

/-- Theorem 1, the randomized-report interpretation of an extra row. -/
theorem randomDomination {Y : Type*} [Fintype Y] [Nonempty Y]
    (h ell : Y → ℝ) (c : ℝ) (hc : 0 < c) :
    (∑ y, max 0 (c + h y - ell y)) ≤ c ↔
    ∃ q : Y → ℝ, Probability q ∧ ∀ y, h y + c * (1 - q y) ≤ ell y := by
  sorry

/-- Corollary 2, binary truth distributions with arbitrary reports. -/
theorem rfPolytomies (n : ℕ) (hn : 4 ≤ n) (C : ℝ) (hC : 0 < C) :
    UniversalRF n C true false ↔ C ≤ (3 : ℝ)/2 := by
  sorry

/-- Corollary 2, equal truth and report domains. -/
theorem rfSquare (n : ℕ) (hn : 4 ≤ n) (C : ℝ) (hC : 0 < C) :
    (UniversalRF n C false false ↔ C ≤ 1) ∧
    (UniversalRF n C true true ↔ n = 4 ∨ C ≤ 2) := by
  sorry

/-- Theorem 3, uniform-subset witness in the probability simplex with a mode margin. -/
theorem extremalWitness {Y : Type*} [Fintype Y] [DecidableEq Y]
    (i : Y) (e : Y → ℝ) (g : ℝ) (hg : 0 ≤ g) (hg' : g ≤ 1) :
    ∃ S : Finset Y, i ∈ S ∧ Probability (witness g i S) ∧
      HasMargin (witness g i S) i g ∧
      ∀ p : Y → ℝ, Probability p → HasMargin p i g →
        (∑ y, p y * e y) ≤ ∑ y, witness g i S y * e y := by
  sorry

end ModeLoss

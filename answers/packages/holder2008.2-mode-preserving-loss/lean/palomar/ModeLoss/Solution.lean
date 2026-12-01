module
public import ModeLoss.Results
public section

namespace ModeLossChallenge
open ModeLoss
open scoped BigOperators

theorem lossCriterion {Y U : Type*} [Fintype Y] [Fintype U] [DecidableEq Y]
    (hY : 2 ≤ Fintype.card Y) (L : Sum Y U → Y → ℝ) :
    Preserves L ↔ BlockBudget L :=
  ModeLoss.lossCriterion hY L

theorem randomDomination {Y : Type*} [Fintype Y] [Nonempty Y]
    (h ell : Y → ℝ) (c : ℝ) (hc : 0 < c) :
    (∑ y, max 0 (c + h y - ell y)) ≤ c ↔
    ∃ q : Y → ℝ, Probability q ∧ ∀ y, h y + c * (1 - q y) ≤ ell y :=
  ModeLoss.randomDomination h ell c hc

theorem rfPolytomies (n : ℕ) (hn : 4 ≤ n) (C : ℝ) (hC : 0 < C) :
    UniversalRF n C true false ↔ C ≤ (3 : ℝ)/2 :=
  ModeLoss.rfPolytomies n hn C hC

theorem rfSquare (n : ℕ) (hn : 4 ≤ n) (C : ℝ) (hC : 0 < C) :
    (UniversalRF n C false false ↔ C ≤ 1) ∧
    (UniversalRF n C true true ↔ n = 4 ∨ C ≤ 2) :=
  ModeLoss.rfSquare n hn C hC

theorem extremalWitness {Y : Type*} [Fintype Y] [DecidableEq Y]
    (i : Y) (e : Y → ℝ) (g : ℝ) (hg : 0 ≤ g) (hg' : g ≤ 1) :
    ∃ S : Finset Y, i ∈ S ∧ Probability (witness g i S) ∧
      HasMargin (witness g i S) i g ∧
      ∀ p : Y → ℝ, Probability p → HasMargin p i g →
        (∑ y, p y * e y) ≤ ∑ y, witness g i S y * e y :=
  ModeLoss.extremalWitness i e g hg hg'

end ModeLossChallenge

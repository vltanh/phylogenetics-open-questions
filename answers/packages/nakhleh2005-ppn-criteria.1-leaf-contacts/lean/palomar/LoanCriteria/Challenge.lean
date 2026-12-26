import LoanCriteria.Defs

namespace LoanCriteriaChallenge
open LoanCriteria

theorem colored_history_minimum {L V S : Type*} [Fintype L] [Fintype S]
    (adj : V → V → Prop) (contacts : L → L → Prop)
    (symmetric : ∀ ⦃x y⦄, contacts x y → contacts y x) (parent : L → V) (tip : L → S)
    (observed : Function.Surjective tip) (color : V → S) (budget : ℕ) :
    (∃ loanParent, TerminalHistory adj contacts parent tip color loanParent ∧
      loanCount loanParent ≤ budget) ↔
    ComponentConditions adj contacts parent tip color ∧
      predictedLoans parent tip color ≤ budget := by
  sorry

theorem five_leaf_frontier :
    (∀ A : Finset (Fin 5 × Fin 5), sortedEdges A → A.card ≤ 2 →
      ∀ budget, ¬ fitsUnder fiveParents fiveCharacters A budget) ∧
    (∀ A : Finset (Fin 5 × Fin 5), sortedEdges A → A.card ≤ 3 →
      ¬ fitsUnder fiveParents fiveCharacters A 5) ∧
    (∃ A : Finset (Fin 5 × Fin 5), sortedEdges A ∧ A.card = 3 ∧
      fitsUnder fiveParents fiveCharacters A 6) ∧
    (∃ A : Finset (Fin 5 × Fin 5), sortedEdges A ∧ A.card = 4 ∧
      fitsUnder fiveParents fiveCharacters A 4) := by
  sorry

theorem six_leaf_unique_two (A : Finset (Fin 6 × Fin 6))
    (sorted : sortedEdges A) (bound : A.card ≤ 2) (budget : ℕ) :
    fitsUnder sixParents sixCharacters A budget ↔
      A = {(0, 3), (0, 4)} ∧ 4 ≤ budget := by
  sorry

theorem six_leaf_three :
    (∀ A : Finset (Fin 6 × Fin 6), sortedEdges A →
      ¬ fitsUnder sixParents sixCharacters A 2) ∧
    fitsUnder sixParents sixCharacters {(0, 3), (0, 4), (2, 5)} 3 := by
  sorry

theorem five_floor (A : Finset (Fin 5 × Fin 5)) (sorted : sortedEdges A)
    (budget : ℕ) (fits : fitsUnder fiveParents fiveCharacters A budget) : 4 ≤ budget := by
  sorry

theorem six_weighted_frontier (t : ℕ) (pos : 1 ≤ t) :
    (∀ A, sortedEdges A → ∀ b, weightedFits A t b →
      t + 2 ≤ b ∧ (A.card ≤ 2 → 2 * t + 2 ≤ b)) ∧
    weightedFits {(0,3),(0,4)} t (2 * t + 2) ∧
    weightedFits {(0,3),(0,4),(2,5)} t (t + 2) := by
  sorry

end LoanCriteriaChallenge

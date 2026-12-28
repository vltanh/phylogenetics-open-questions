module

public import LoanCriteria.Defs
public import LoanCriteria.GridDefs
public import LoanCriteria.BudgetDefs
public import LoanCriteria.ExampleDefs

@[expose] public section
namespace LoanCriteriaChallenge
open LoanCriteria

theorem history_normalization {V S : Type*} [Fintype V] (G : Genetic V) (q : V → V)
    (c : V → S) (hq : ConvexHistory G q c) :
    ConvexHistory G (normalize G q c) c ∧
      ∀ x, normalize G q c x ≠ G.parent x ↔ x ∈ transmissions G q c := by
  sorry

theorem genetic_lower_bound {V S : Type*} [Fintype V] [Fintype S] (G : Genetic V)
    (q : V → V) (c : V → S) (hq : ConvexHistory G q c) :
    (starts G G.parent c).card ≤ Fintype.card S + (transmissions G q c).card := by
  sorry

theorem optimum_exists {V S : Type*} [Fintype V] [Fintype S] (G : Genetic V)
    (h : ℕ) (tip : V → S) : ∃ c, OptimalColor G h tip c := by
  sorry

theorem optimal_continues {V S : Type*} [Fintype V] (G : Genetic V) (h : ℕ)
    (grid : Grid G h) (tip c : V → S) (best : OptimalColor G h tip c) :
    Continues G h c := by
  sorry

theorem join_origins {V S : Type*} [Fintype V] [Fintype S] (G : Genetic V) (h : ℕ)
    (grid : Grid G h) (c : V → S) (onto : Function.Surjective c) (hc : Continues G h c) :
    ∃ q, ConvexHistory G q c ∧ (∀ x, q x ≠ G.parent x → c (q x) = c x) ∧
      (transmissions G q c).card + Fintype.card S = (starts G G.parent c).card := by
  sorry

theorem exact_loan_optimum {V S : Type*} [Fintype V] [Fintype S] (G : Genetic V) (h : ℕ)
    (grid : Grid G h) (tip : V → S) (seen : ∀ s, ∃ x, G.date x = h ∧ tip x = s)
    (c : V → S) (best : OptimalColor G h tip c) :
    (∃ q, ConvexHistory G q c ∧ (transmissions G q c).card + Fintype.card S =
      (starts G G.parent c).card) ∧
    ∀ d q, Extension G h tip d → ConvexHistory G q d →
      (starts G G.parent c).card ≤ (transmissions G q d).card + Fintype.card S := by
  sorry

theorem choices_exact {V S : Type*} [Fintype V] [Fintype S] (G : Genetic V)
    (h : ℕ) (tip : V → S) (a : Row (Sym2 V)) :
    a ∈ choices G h tip ↔ ∃ q c, Extension G h tip c ∧ ConvexHistory G q c ∧
      (∀ x, q x ≠ G.parent x → c (q x) = c x) ∧ optionRow G q c = a := by
  sorry

theorem compatible_iff {V S : Type*} [Fintype V] [Fintype S] (G : Genetic V)
    (h : ℕ) (tip : V → S) :
    (∅,0) ∈ choices G h tip ↔ ∃ c, Extension G h tip c ∧ ConvexHistory G G.parent c := by
  sorry

theorem prune_covers {E : Type*} (A : Finset (Row E)) (y : Row E) (hy : y ∈ A) :
    ∃ x ∈ prune A, Uses x y := by
  sorry

theorem search_correct {E : Type*} (r : List (Finset (Row E))) :
    search r ⊆ products r ∧ ∀ y ∈ products r, ∃ x ∈ search r, Uses x y := by
  sorry

theorem contact_bound {E : Type*} (r : List (Finset (Row E)))
    (cost : ∀ A ∈ r, ∀ a ∈ A, a.1.card ≤ a.2) (y : Row E) (hy : y ∈ products r) :
    y.1.card ≤ y.2 := by
  sorry

theorem fits_iff {E : Type*} (K : Finset (List (Finset (Row E)))) (b p l : ℕ) :
    Fits K b p l ↔ Within (scores K) b p l := by
  sorry

theorem boundary_test {E : Type*} (K : Finset (List (Finset (Row E)))) (b p l : ℕ) :
    Exact K b p l ↔ Boundary (Fits K) b p l := by
  sorry

theorem exact_frontier {E : Type*} (K : Finset (List (Finset (Row E)))) (b p l : ℕ) :
    Exact K b p l ↔ Fair (scores K) b p l := by
  sorry

theorem simultaneous_minima (A : Finset Score) (B P L : ℕ)
    (minimum : ∀ s ∈ A, B ≤ s.1 ∧ P ≤ s.2.1 ∧ L ≤ s.2.2) :
    Within A B P L ↔ (B,P,L) ∈ A := by
  sorry

theorem support_cap {A : Set (ℕ × ℕ)} (m : ℕ)
    (benchmark : ∃ k ≤ m, (k,m) ∈ A)
    (trim : ∀ p l, (p,l) ∈ A → ∃ i ≤ p, ∃ j ≤ l, (i,j) ∈ A ∧ i ≤ j) (p l : ℕ)
    (mem : (p,l) ∈ A) (minimal : ∀ i j, (i,j) ∈ A → i ≤ p → j ≤ l → i = p ∧ j = l) :
    p ≤ l ∧ p ≤ m := by
  sorry

theorem cherry_obstruction (P : Side → Prop) (tree : SplitSystem P)
    (pc : P patC) (b d : ℕ) (hb : CutCost P patB b) (hd : CutCost P patD d) :
    (P patA → 2 ≤ b) ∧ (2 ≤ b ∨ 2 ≤ d) := by
  sorry

theorem score_envelope (P : Side → Prop) (tree : SplitSystem P) (a b c d : ℕ)
    (ha : CutCost P patA a) (hb : CutCost P patB b)
    (hc : CutCost P patC c) (hd : CutCost P patD d) :
    7 ≤ weightedBad a b c d ∧
    10 ≤ 2*a + 5*b + 6*c + 2*d ∧
    (weightedBad a b c d < 10 → 11 ≤ 2*a + 5*b + 6*c + 2*d) ∧
    (weightedBad a b c d < 9 → 12 ≤ 2*a + 5*b + 6*c + 2*d) := by
  sorry

theorem efficient_middle (P : Side → Prop) (tree : SplitSystem P) (a b c d : ℕ)
    (ha : CutCost P patA a) (hb : CutCost P patB b)
    (hc : CutCost P patC c) (hd : CutCost P patD d)
    (p l : ℕ) (floor : 2*a + 5*b + 6*c + 2*d ≤ l)
    (ceiling : l ≤ p * weightedBad a b c d)
    (ib : weightedBad a b c d ≤ 9) (ip : p ≤ 2) (il : l ≤ 11) :
    weightedBad a b c d = 9 ∧ p = 2 ∧ l = 11 := by
  sorry

theorem six_clock (t : Fin 3) :
    geneticSix t 10 = 10 ∧ (∀ x, x ≠ 10 → datesSix t (geneticSix t x) < datesSix t x) ∧
    (contactsSix t).card = 2 ∧ ∀ i, historySix t i 10 = 10 := by
  sorry

theorem six_histories (t : Fin 3) (i : Fin 4) : validSix t i := by
  sorry

theorem witness_realization (t : Fin 3) :
    ∃ G : Genetic (Fin 11), G.parent = geneticSix t ∧ G.date = datesSix t ∧
      (contactsSix t).card = 2 ∧ ∀ i,
        ConvexHistory G (historySix t i) (colorsSix t i) ∧
        (transmissions G (historySix t i) (colorsSix t i)).card = loansSix t i ∧
        (∀ x, historySix t i x ≠ G.parent x →
          (x,historySix t i x) ∈ contactsSix t ∨ (historySix t i x,x) ∈ contactsSix t) := by
  sorry

theorem witness_totals (t : Fin 3) :
    weightedBad (loansSix t 0) (loansSix t 1) (loansSix t 2) (loansSix t 3) =
      ![7,9,10] t ∧
    2 * loansSix t 0 + 5 * loansSix t 1 + 6 * loansSix t 2 + 2 * loansSix t 3 =
      ![12,11,10] t := by
  sorry

theorem unsupported_network (x y z : ℝ) (positiveLoan : 0 < z) :
    7*x + 2*y + 12*z < 9*x + 2*y + 11*z ∨
      10*x + 2*y + 10*z < 9*x + 2*y + 11*z := by
  sorry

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

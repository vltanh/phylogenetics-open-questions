import HybridBudget.Defs

set_option autoImplicit false

open scoped BigOperators

namespace HybridBudgetChallenge

open HybridBudget

/-- Restrict a witness without increasing either bound. -/
theorem restrictWitness {X Y : Finset ℕ} {T : Table} {k r : ℕ}
    (hT : TableOn T X) (hY : Y ⊆ X) (hn : Y.Nonempty) :
    Feasible X T k r → Feasible Y (restrictTable T Y) k r := by
  sorry

/-- A dominating representative of a tree-compatible SN-set preserves every budget threshold. -/
theorem pruneSN {X S : Finset ℕ} {T : Table} {x k r : ℕ}
    (hT : Dense T X) (hS : S ⊆ X) (hsn : SNSet T S)
    (hdom : Dominates T S x) (htree : Feasible S (restrictTable T S) 0 0) :
    Feasible X T k r ↔
      Feasible (insert x (X \ S)) (restrictTable T (insert x (X \ S))) k r := by
  sorry

/-- Every complete sequence of safe reductions has the same result up to relabelling. -/
theorem uniqueCore {P Q R : Profile}
    (hd : Dense P.2 P.1)
    (hQ : Relation.ReflTransGen Reduces P Q) (hR : Relation.ReflTransGen Reduces P R)
    (hiQ : Irreducible Q) (hiR : Irreducible R) :
    ProfileIso Q R := by
  sorry

/-- Blocks with at most two exits can be removed without losing triplets. -/
theorem normalizedBudget {X : Finset ℕ} {T : Table} {k r : ℕ}
    (hT : TableOn T X) (hne : X.Nonempty) :
    Feasible X T k r → Feasible X T k (min r (k * ((X.card - 1) / 2))) := by
  sorry

/-- Merge a binary collection of caterpillars to display every triplet on the core. -/
theorem universalBudget {X : Finset ℕ} {T : Table}
    (hT : TableOn T X) (hne : X.Nonempty) :
    Feasible X T (X.card * (X.card - 1)) (X.card * (X.card - 1)) := by
  sorry

/-- All fully ambiguous SN triplets need at least one hybrid beyond the number of modules. -/
theorem moduleTotalLower {m k r : ℕ} {X : Finset ℕ} {T : Table} {A : Fin m → Group}
    (hA : Modules X T A) (h : Feasible X T k r) :
    m + 1 ≤ r := by
  sorry

/-- A block governing g of the modules needs at least g+1 hybrids. -/
theorem moduleCapLower {m k r : ℕ} {X : Finset ℕ} {T : Table} {A : Fin m → Group}
    (hA : Modules X T A) (h : Feasible X T k r) :
    2 ≤ k ∧ m + ceilDiv m (k - 1) ≤ r := by
  sorry

theorem capTwoExact {m r : ℕ} {X : Finset ℕ} {T : Table} {A : Fin m → Group} {M : Network}
    (hA : MacroProfile X T A M) :
    Feasible X T 2 r ↔ 2 * m ≤ r := by
  sorry

theorem capThreeUpper {m : ℕ} {X : Finset ℕ} {T : Table} {A : Fin m → Group} {M : Network}
    (hA : MacroProfile X T A M) :
    Feasible X T 3 (2 * m - cherryCount A M) := by
  sorry

theorem capThreeExact {m r : ℕ} {X : Finset ℕ} {T : Table} {A : Fin m → Group} {M : Network}
    (hA : MacroProfile X T A M) (hC : cherryCount A M = m / 2) :
    Feasible X T 3 r ↔ m + ceilDiv m 2 ≤ r := by
  sorry

end HybridBudgetChallenge

module

public import HybridBudget

@[expose] public section

open HybridBudget Finset

namespace HybridBudgetChallenge

theorem restrictWitness {X Y : Finset ℕ} {T : Table} {k r : ℕ}
    (hT : TableOn T X) (hY : Y ⊆ X) (hn : Y.Nonempty) :
    Feasible X T k r → Feasible Y (restrictTable T Y) k r := by
  exact HybridBudget.restrictWitness hT hY hn

theorem pruneSN {X S : Finset ℕ} {T : Table} {x k r : ℕ}
    (hT : Dense T X) (hS : S ⊆ X) (hsn : SNSet T S)
    (hdom : Dominates T S x) (htree : Feasible S (restrictTable T S) 0 0) :
    Feasible X T k r ↔
      Feasible (insert x (X \ S)) (restrictTable T (insert x (X \ S))) k r := by
  exact HybridBudget.pruneSN hT hS hsn hdom htree

theorem coreExists {P : Profile} : ∃ Q, Relation.ReflTransGen Reduces P Q ∧ Irreducible Q := by
  exact HybridBudget.coreExists

theorem uniqueCore {P Q R : Profile}
    (hd : Dense P.2 P.1)
    (hQ : Relation.ReflTransGen Reduces P Q) (hR : Relation.ReflTransGen Reduces P R)
    (hiQ : Irreducible Q) (hiR : Irreducible R) :
    ProfileIso Q R := by
  exact HybridBudget.uniqueCore hd hQ hR hiQ hiR

theorem universalLinear {X : Finset ℕ} {T : Table} (hT : TableOn T X) (hn : X.Nonempty) :
    Feasible X T (X.card - 1) (X.card - 1) := by
  exact HybridBudget.universalLinear hT hn

theorem universalBudget {X : Finset ℕ} {T : Table}
    (hT : TableOn T X) (hne : X.Nonempty) :
    Feasible X T (X.card * (X.card - 1)) (X.card * (X.card - 1)) := by
  exact HybridBudget.universalBudget hT hne

theorem normalizedBudget {X : Finset ℕ} {T : Table} {k r : ℕ}
    (hT : TableOn T X) (hne : X.Nonempty) :
    Feasible X T k r → Feasible X T k (min r (k * ((X.card - 1) / 2))) := by
  exact HybridBudget.normalizedBudget hT hne

theorem linearBudget {X : Finset ℕ} {T : Table} {k r : ℕ}
    (hT : TableOn T X) (hne : X.Nonempty) :
    Feasible X T k r → Feasible X T k (min r (X.card - 1)) := by
  exact HybridBudget.linearBudget hT hne

theorem universalExact {X : Finset ℕ} {T : Table} {k r : ℕ}
    (hT : TableOn T X) (size : 3 ≤ X.card)
    (full : ∀ t : Triplet, t.valid X → Demands T t) :
    Feasible X T k r ↔ X.card - 1 ≤ k ∧ X.card - 1 ≤ r := by
  exact HybridBudget.universalExact hT size full

theorem vertexCount {N : Network} {X : Finset ℕ} (h : BinaryOn N X) :
    N.size + 1 = 2 * X.card + 2 * count N := by
  exact HybridBudget.vertexCount h

theorem codeCount (X : Finset ℕ) (n : ℕ) :
    Fintype.card (Code X n) = n * (((n+1)*(n+1)*(X.card+1))^n) := by
  exact HybridBudget.codeCount X n

theorem exactSearch {X : Finset ℕ} {T : Table} {k r : ℕ}
    (hT : TableOn T X) (hn : X.Nonempty) :
    Feasible X T k r ↔ ∃ b, Solver.optimum X T k = some b ∧ b ≤ r := by
  exact HybridBudget.exactSearch hT hn

theorem coreSearch {P Q : Profile} {k r : ℕ}
    (d : Dense P.2 P.1) (hn : P.1.Nonempty)
    (h : Relation.ReflTransGen Reduces P Q) :
    Feasible P.1 P.2 k r ↔ ∃ b, Solver.optimum Q.1 Q.2 k = some b ∧ b ≤ r := by
  exact HybridBudget.coreSearch d hn h

theorem moduleTotalLower {m k r : ℕ} {X : Finset ℕ} {T : Table} {A : Fin m → Group}
    (hA : Modules X T A) (h : Feasible X T k r) :
    m + 1 ≤ r := by
  exact HybridBudget.moduleTotalLower hA h

theorem moduleCapLower {m k r : ℕ} {X : Finset ℕ} {T : Table} {A : Fin m → Group}
    (hA : Modules X T A) (h : Feasible X T k r) :
    2 ≤ k ∧ m + ceilDiv m (k - 1) ≤ r := by
  exact HybridBudget.moduleCapLower hA h

theorem modulesIrreducible {m : ℕ} {X : Finset ℕ} {T : Table} {A : Fin m → Group}
    (hA : Modules X T A) : Irreducible (X,T) := by
  exact HybridBudget.modulesIrreducible hA

theorem capTwoExact {m r : ℕ} {X : Finset ℕ} {T : Table} {A : Fin m → Group} {M : Network}
    (hA : MacroProfile X T A M) :
    Feasible X T 2 r ↔ 2 * m ≤ r := by
  exact HybridBudget.capTwoExact hA

theorem capThreeOptimal {m r : ℕ} {X : Finset ℕ} {T : Table} {A : Fin m → Group} {M : Network}
    (hA : MacroProfile X T A M) :
    Feasible X T 3 r ↔ m + ceilDiv m 2 ≤ r := by
  exact HybridBudget.capThreeOptimal hA

theorem cherryBound {m : ℕ} {X : Finset ℕ} {T : Table} {A : Fin m → Group} {M : Network}
    (hA : MacroProfile X T A M) : 2 * cherryCount A M ≤ m := by
  exact HybridBudget.cherryBound hA

theorem capThreeUpper {m : ℕ} {X : Finset ℕ} {T : Table} {A : Fin m → Group} {M : Network}
    (hA : MacroProfile X T A M) :
    Feasible X T 3 (2 * m - cherryCount A M) := by
  exact HybridBudget.capThreeUpper hA

theorem capThreeExact {m r : ℕ} {X : Finset ℕ} {T : Table} {A : Fin m → Group} {M : Network}
    (hA : MacroProfile X T A M) (hC : cherryCount A M = m / 2) :
    Feasible X T 3 r ↔ m + ceilDiv m 2 ≤ r := by
  exact HybridBudget.capThreeExact hA hC

theorem combOptimal {X : Finset ℕ} {T : Table} {d k r : ℕ} {A : Fin d → Group}
    (h : Comb X T A) (small : d = 3 ∨ d = 4) (cap : d+1 ≤ k) :
    Feasible X T k r ↔ d+1 ≤ r := by
  exact HybridBudget.combOptimal h small cap

theorem packedUpper {X : Finset ℕ} {T : Table} {m b k : ℕ}
    (h : Packing k X T m b) : Feasible X T k (m+b) := by
  exact HybridBudget.packedUpper h

theorem packedOptimal {X : Finset ℕ} {T : Table} {m b k r : ℕ} {A : Fin m → Group}
    (h : Modules X T A) (p : Packing k X T m b) (tight : b = ceilDiv m (k-1)) :
    Feasible X T k r ↔ m+b ≤ r := by
  exact HybridBudget.packedOptimal h p tight

end HybridBudgetChallenge

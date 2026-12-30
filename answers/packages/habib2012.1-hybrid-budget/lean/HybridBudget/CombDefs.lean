module

public import HybridBudget.SearchDefs

set_option autoImplicit false

@[expose] public section

namespace HybridBudget

open Finset Relation

/-- The caterpillars have outer module 1, then 0, with the remaining modules deepest. -/
def Comb {d : ℕ} (X : Finset ℕ) (T : Table) (A : Fin d → Group) : Prop :=
  Modules X T A ∧
  ∀ i j l, i ≠ j → i ≠ l → j ≠ l → ∀ p q s,
    Demands T ⟨A i p, A j q, A l s⟩ →
      l.val = 1 ∨ (l.val = 0 ∧ i.val ≠ 1 ∧ j.val ≠ 1)

/-- Split off a sequence of subprofiles, recording modules and pieces. -/
inductive Packing (k : ℕ) : Finset ℕ → Table → ℕ → ℕ → Prop
  | tree {X T} (tree : Feasible X T 0 0) : Packing k X T 0 0
  | step {X S T x m b d} {A : Fin d → Group} (table : TableOn T X) (sub : S ⊆ X)
      (sn : SNSet T S) (dom : Dominates T S x)
      (shape : (d ≤ 2 ∧ ∃ M, MacroProfile S (restrictTable T S) A M) ∨
        ((d = 3 ∨ d = 4) ∧ Comb S (restrictTable T S) A))
      (cap : d+1 ≤ k)
      (tail : Packing k (insert x (X \ S)) (restrictTable T (insert x (X \ S))) m b) :
      Packing k X T (m+d) (b+1)

end HybridBudget

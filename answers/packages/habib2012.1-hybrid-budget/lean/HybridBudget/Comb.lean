module

public import HybridBudget.Comb3
public import HybridBudget.Comb4

set_option autoImplicit false

@[expose] public section

namespace HybridBudget

open Finset Relation

theorem combOptimal {X : Finset ℕ} {T : Table} {d k r : ℕ} {A : Fin d → Group}
    (h : Comb X T A) (small : d = 3 ∨ d = 4) (cap : d+1 ≤ k) :
    Feasible X T k r ↔ d+1 ≤ r := by
  constructor
  · exact moduleTotalLower h.1
  intro budget
  rcases small with rfl|rfl
  · exact (Boards.cost3 h).mono cap budget
  exact (Boards.cost4 h).mono cap budget

theorem packedUpper {X : Finset ℕ} {T : Table} {m b k : ℕ}
    (h : Packing k X T m b) : Feasible X T k (m+b) := by
  induction h with
  | tree f => exact f.mono (by omega) le_rfl
  | @step X S T x m b d A table sub sn dom shape cap tail ih =>
    have part : Feasible S (restrictTable T S) k (d+1) := by
      rcases shape with ⟨w,M,h⟩|⟨w,h⟩
      · have p := h.1.2.1
        by_cases e : d = 1
        · exact ((capTwoExact h).mpr (by omega : 2*d ≤ d+1)).mono (by omega) le_rfl
        exact ((capThreeOptimal h).mpr
          (by unfold ceilDiv;omega : d + ceilDiv d 2 ≤ d+1)).mono (by omega) le_rfl
      exact (combOptimal h w cap).mpr le_rfl
    exact (graft_budget table sub sn dom part ih).mono le_rfl (by omega)

theorem packedOptimal {X : Finset ℕ} {T : Table} {m b k r : ℕ} {A : Fin m → Group}
    (h : Modules X T A) (p : Packing k X T m b) (tight : b = ceilDiv m (k-1)) :
    Feasible X T k r ↔ m+b ≤ r := by
  subst b
  exact ⟨fun w => (moduleCapLower h w).2,fun j => (packedUpper p).mono le_rfl j⟩

end HybridBudget

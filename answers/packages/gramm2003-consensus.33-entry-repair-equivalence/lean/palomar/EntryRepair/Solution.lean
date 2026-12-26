module

public import EntryRepair.Main

@[expose] public section

namespace EntryRepairChallenge

open EntryRepair

variable {R C A P : Type} [DecidableEq A]

theorem weighted_budget_equivalence (cells : List (R × C)) (weight : R → C → Nat)
    (M : Matrix R C A) (P : Type) (budget : Nat) :
    RemovalBudget cells weight M P budget ↔ CorrectionBudget cells weight M P budget := by
  exact EntryRepair.weighted_budget_equivalence cells weight M P budget

omit [DecidableEq A] in
theorem consistent_iff_fits [Inhabited A] (M : Matrix R C A) (side : R → P) :
    ConsistentPartition M side ↔ ∃ hap : P → C → A, Fits M side hap := by
  exact EntryRepair.consistent_iff_fits M side

theorem erase_graph_induced (M : Matrix R C Bool) (mask : R → C → Bool)
    (u v : Vertex R C) :
    GraphAdj (erase M mask) u v ↔
      GraphAdj M u v ∧ Survives mask u ∧ Survives mask v := by
  exact EntryRepair.erase_graph_induced M mask u v

theorem erased_graph_iff_assembly (M : Matrix R C Bool) (mask : R → C → Bool) :
    TwoColorable (erase M mask) ↔
      ∃ side : R → Bool, ∃ hap : Bool → C → Bool, Fits (erase M mask) side hap := by
  exact EntryRepair.erased_graph_iff_assembly M mask

theorem removal_budget_iff_graph (cells : List (R × C)) (weight : R → C → Nat)
    (M : Matrix R C Bool) (budget : Nat) :
    RemovalBudget cells weight M Bool budget ↔
      ∃ mask : R → C → Bool, TwoColorable (erase M mask) ∧
        cost cells weight M (erase M mask) ≤ budget := by
  exact EntryRepair.removal_budget_iff_graph cells weight M budget

end EntryRepairChallenge

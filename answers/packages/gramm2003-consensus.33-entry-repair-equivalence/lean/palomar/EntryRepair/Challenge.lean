module

public import EntryRepair.Defs
public import EntryRepair.DeletionDefs
public import EntryRepair.PaddingDefs

@[expose] public section

namespace EntryRepairChallenge
open EntryRepair

theorem weighted_budget_equivalence {R C A : Type} [DecidableEq A] (cells : List (R × C))
    (weight : R → C → Nat)
    (M : Matrix R C A) (P : Type) (budget : Nat) :
    RemovalBudget cells weight M P budget ↔ CorrectionBudget cells weight M P budget := by
  sorry

theorem repair_sameSupport {R C A P : Type} (M : Matrix R C A) (side : R → P) (hap : P → C → A) :
    SameSupport M (repair M side hap) := by
  sorry

theorem repair_fits {R C A P : Type} (M : Matrix R C A) (side : R → P) (hap : P → C → A) :
    Fits (repair M side hap) side hap := by
  sorry

theorem repair_cost_le_erasure {R C A P : Type} [DecidableEq A] (cells : List (R × C))
    (weight : R → C → Nat)
    (M : Matrix R C A) (mask : R → C → Bool) (side : R → P) (hap : P → C → A)
    (fits : Fits (erase M mask) side hap) :
    cost cells weight M (repair M side hap) ≤ cost cells weight M (erase M mask) := by
  sorry

theorem erase_changes_fits {R C A P : Type} [DecidableEq A] (M N : Matrix R C A) (side : R → P)
    (hap : P → C → A)
    (fits : Fits N side hap) : Fits (erase M (changeMask M N)) side hap := by
  sorry

theorem erase_changes_cost_eq {R C A : Type} [DecidableEq A] (cells : List (R × C)) (weight : R → C → Nat)
    (M N : Matrix R C A) (support : SameSupport M N) :
    cost cells weight M (erase M (changeMask M N)) = cost cells weight M N := by
  sorry

theorem consistent_iff_fits {R C A P : Type} [Inhabited A] (M : Matrix R C A) (side : R → P) :
    ConsistentPartition M side ↔ ∃ hap : P → C → A, Fits M side hap := by
  sorry

theorem erase_graph_induced {R C : Type} (M : Matrix R C Bool) (mask : R → C → Bool)
    (u v : Vertex R C) :
    GraphAdj (erase M mask) u v ↔
      GraphAdj M u v ∧ Survives mask u ∧ Survives mask v := by
  sorry

theorem graphAdj_symmetric {R C : Type} (M : Matrix R C Bool) :
    ∀ u v, GraphAdj M u v → GraphAdj M v u := by
  sorry

theorem graphAdj_irreflexive {R C : Type} (M : Matrix R C Bool) :
    ∀ u, ¬ GraphAdj M u u := by
  sorry

theorem erased_graph_iff_assembly {R C : Type} (M : Matrix R C Bool) (mask : R → C → Bool) :
    TwoColorable (erase M mask) ↔
      ∃ side : R → Bool, ∃ hap : Bool → C → Bool, Fits (erase M mask) side hap := by
  sorry

theorem removal_budget_iff_graph {R C : Type} (cells : List (R × C)) (weight : R → C → Nat)
    (M : Matrix R C Bool) (budget : Nat) :
    RemovalBudget cells weight M Bool budget ↔
      ∃ mask : R → C → Bool, TwoColorable (erase M mask) ∧
        cost cells weight M (erase M mask) ≤ budget := by
  sorry

theorem twoColorable_iff_partition {R C : Type} (M : Matrix R C Bool) :
    TwoColorable M ↔ ∃ side : R → Bool, ConsistentPartition M side := by
  sorry

theorem protected_iff_oct {U V : Type} (G : Sum U V → Sum U V → Prop) (items : List V)
    (distinct : items.Nodup) (cover : ∀ v, v ∈ items) (k : Nat) :
    Protected G items k ↔ OCT (copies G k) k := by
  sorry

theorem row_coloring {R C : Type} (M : Matrix R C Bool) (d : R → Bool) :
    Colored (RowAdj M) d ↔
      ∃ s : R → Bool, ∃ h : Bool → C → Bool, Fits (erase M (fun r _ => d r)) s h := by
  sorry

theorem row_budget_oct {R C : Type} (M : Matrix R C Bool) (rows : List R)
    (distinct : rows.Nodup) (cover : ∀ r, r ∈ rows) (k : Nat) :
    RowBudget M rows k ↔ OCT (copies (RowAdj M) k) k := by
  sorry

theorem column_coloring {R C : Type} (M : Matrix R C Bool) (d : C → Bool) :
    Colored (ColumnAdj M) d ↔
      ∃ s : R → Bool, ∃ h : Bool → C → Bool, Fits (erase M (fun _ c => d c)) s h := by
  sorry

theorem column_budget_oct {R C : Type} (M : Matrix R C Bool) (cols : List C)
    (distinct : cols.Nodup) (cover : ∀ c, c ∈ cols) (k : Nat) :
    ColumnBudget M cols k ↔ OCT (copies (ColumnAdj M) k) k := by
  sorry

theorem actual_cost {R C : Type} (M : Matrix R C Bool) (mask : R → C → Bool)
    (cells : List (R × C)) :
    cost cells (fun _ _ => 1) M (erase M mask) = (cells.filter (actual M mask)).length := by
  sorry

theorem entry_coloring {R C : Type} (M : Matrix R C Bool) (mask : R → C → Bool) :
    Colored (GraphAdj M) (Function.uncurry mask) ↔ TwoColorable (erase M mask) := by
  sorry

theorem entry_budget_oct {R C : Type} (M : Matrix R C Bool) (cells : List (R × C))
    (distinct : cells.Nodup) (cover : ∀ p, p ∈ cells) (k : Nat) :
    RemovalBudget cells (fun _ _ => 1) M Bool k ↔ OCT (copies (GraphAdj M) k) k := by
  sorry

theorem single_gap {R : Type} (M : Matrix R Nat Bool) (start stop : R → Nat)
    (nonempty : ∀ r, start r < stop r)
    (gapless : ∀ r c, (M r c).isSome = true ↔ start r ≤ c ∧ c < stop r)
    (r : R) (c : Nat) (t : Fin 3) :
    3 * start r < 3 * start r + 1 ∧ 3 * start r + 1 < 3 * stop r - 1 ∧
    ((pad M start r (c,t)).isSome = true ↔
      3 * start r ≤ 3*c+t.val ∧ 3*c+t.val < 3 * stop r ∧
      3*c+t.val ≠ 3 * start r + 1) := by
  sorry

theorem pad_budget {R : Type} (M : Matrix R Nat Bool) (start : R → Nat)
    (cells : List (R × Nat)) (k : Nat) :
    RemovalBudget (blocks cells) (fun _ _ => 1) (pad M start) Bool k ↔
      RemovalBudget cells (fun _ _ => 1) M Bool k := by
  sorry

end EntryRepairChallenge

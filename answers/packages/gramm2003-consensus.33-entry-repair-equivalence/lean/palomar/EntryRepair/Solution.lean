module

public import EntryRepair

@[expose] public section

namespace EntryRepairChallenge
open EntryRepair

theorem weighted_budget_equivalence {R C A : Type} [DecidableEq A] (cells : List (R × C))
    (weight : R → C → Nat)
    (M : Matrix R C A) (P : Type) (budget : Nat) :
    RemovalBudget cells weight M P budget ↔ CorrectionBudget cells weight M P budget := by
  exact EntryRepair.weighted_budget_equivalence cells weight M P budget

theorem repair_sameSupport {R C A P : Type} (M : Matrix R C A) (side : R → P) (hap : P → C → A) :
    SameSupport M (repair M side hap) := by
  exact EntryRepair.repair_sameSupport M side hap

theorem repair_fits {R C A P : Type} (M : Matrix R C A) (side : R → P) (hap : P → C → A) :
    Fits (repair M side hap) side hap := by
  exact EntryRepair.repair_fits M side hap

theorem repair_cost_le_erasure {R C A P : Type} [DecidableEq A] (cells : List (R × C))
    (weight : R → C → Nat)
    (M : Matrix R C A) (mask : R → C → Bool) (side : R → P) (hap : P → C → A)
    (fits : Fits (erase M mask) side hap) :
    cost cells weight M (repair M side hap) ≤ cost cells weight M (erase M mask) := by
  exact EntryRepair.repair_cost_le_erasure cells weight M mask side hap fits

theorem erase_changes_fits {R C A P : Type} [DecidableEq A] (M N : Matrix R C A) (side : R → P)
    (hap : P → C → A)
    (fits : Fits N side hap) : Fits (erase M (changeMask M N)) side hap := by
  exact EntryRepair.erase_changes_fits M N side hap fits

theorem erase_changes_cost_eq {R C A : Type} [DecidableEq A] (cells : List (R × C)) (weight : R → C → Nat)
    (M N : Matrix R C A) (support : SameSupport M N) :
    cost cells weight M (erase M (changeMask M N)) = cost cells weight M N := by
  exact EntryRepair.erase_changes_cost_eq cells weight M N support

theorem consistent_iff_fits {R C A P : Type} [Inhabited A] (M : Matrix R C A) (side : R → P) :
    ConsistentPartition M side ↔ ∃ hap : P → C → A, Fits M side hap := by
  exact EntryRepair.consistent_iff_fits M side

theorem erase_graph_induced {R C : Type} (M : Matrix R C Bool) (mask : R → C → Bool)
    (u v : Vertex R C) :
    GraphAdj (erase M mask) u v ↔
      GraphAdj M u v ∧ Survives mask u ∧ Survives mask v := by
  exact EntryRepair.erase_graph_induced M mask u v

theorem graphAdj_symmetric {R C : Type} (M : Matrix R C Bool) :
    ∀ u v, GraphAdj M u v → GraphAdj M v u := by
  exact EntryRepair.graphAdj_symmetric M

theorem graphAdj_irreflexive {R C : Type} (M : Matrix R C Bool) :
    ∀ u, ¬ GraphAdj M u u := by
  exact EntryRepair.graphAdj_irreflexive M

theorem erased_graph_iff_assembly {R C : Type} (M : Matrix R C Bool) (mask : R → C → Bool) :
    TwoColorable (erase M mask) ↔
      ∃ side : R → Bool, ∃ hap : Bool → C → Bool, Fits (erase M mask) side hap := by
  exact EntryRepair.erased_graph_iff_assembly M mask

theorem removal_budget_iff_graph {R C : Type} (cells : List (R × C)) (weight : R → C → Nat)
    (M : Matrix R C Bool) (budget : Nat) :
    RemovalBudget cells weight M Bool budget ↔
      ∃ mask : R → C → Bool, TwoColorable (erase M mask) ∧
        cost cells weight M (erase M mask) ≤ budget := by
  exact EntryRepair.removal_budget_iff_graph cells weight M budget

theorem twoColorable_iff_partition {R C : Type} (M : Matrix R C Bool) :
    TwoColorable M ↔ ∃ side : R → Bool, ConsistentPartition M side := by
  exact EntryRepair.twoColorable_iff_partition M

theorem protected_iff_oct {U V : Type} (G : Sum U V → Sum U V → Prop) (items : List V)
    (distinct : items.Nodup) (cover : ∀ v, v ∈ items) (k : Nat) :
    Protected G items k ↔ OCT (copies G k) k := by
  exact EntryRepair.protected_iff_oct G items distinct cover k

theorem row_coloring {R C : Type} (M : Matrix R C Bool) (d : R → Bool) :
    Colored (RowAdj M) d ↔
      ∃ s : R → Bool, ∃ h : Bool → C → Bool, Fits (erase M (fun r _ => d r)) s h := by
  exact EntryRepair.row_coloring M d

theorem row_budget_oct {R C : Type} (M : Matrix R C Bool) (rows : List R)
    (distinct : rows.Nodup) (cover : ∀ r, r ∈ rows) (k : Nat) :
    RowBudget M rows k ↔ OCT (copies (RowAdj M) k) k := by
  exact EntryRepair.row_budget_oct M rows distinct cover k

theorem column_coloring {R C : Type} (M : Matrix R C Bool) (d : C → Bool) :
    Colored (ColumnAdj M) d ↔
      ∃ s : R → Bool, ∃ h : Bool → C → Bool, Fits (erase M (fun _ c => d c)) s h := by
  exact EntryRepair.column_coloring M d

theorem column_budget_oct {R C : Type} (M : Matrix R C Bool) (cols : List C)
    (distinct : cols.Nodup) (cover : ∀ c, c ∈ cols) (k : Nat) :
    ColumnBudget M cols k ↔ OCT (copies (ColumnAdj M) k) k := by
  exact EntryRepair.column_budget_oct M cols distinct cover k

theorem actual_cost {R C : Type} (M : Matrix R C Bool) (mask : R → C → Bool)
    (cells : List (R × C)) :
    cost cells (fun _ _ => 1) M (erase M mask) = (cells.filter (actual M mask)).length := by
  exact EntryRepair.actual_cost M mask cells

theorem entry_coloring {R C : Type} (M : Matrix R C Bool) (mask : R → C → Bool) :
    Colored (GraphAdj M) (Function.uncurry mask) ↔ TwoColorable (erase M mask) := by
  exact EntryRepair.entry_coloring M mask

theorem entry_budget_oct {R C : Type} (M : Matrix R C Bool) (cells : List (R × C))
    (distinct : cells.Nodup) (cover : ∀ p, p ∈ cells) (k : Nat) :
    RemovalBudget cells (fun _ _ => 1) M Bool k ↔ OCT (copies (GraphAdj M) k) k := by
  exact EntryRepair.entry_budget_oct M cells distinct cover k

theorem single_gap {R : Type} (M : Matrix R Nat Bool) (start stop : R → Nat)
    (nonempty : ∀ r, start r < stop r)
    (gapless : ∀ r c, (M r c).isSome = true ↔ start r ≤ c ∧ c < stop r)
    (r : R) (c : Nat) (t : Fin 3) :
    3 * start r < 3 * start r + 1 ∧ 3 * start r + 1 < 3 * stop r - 1 ∧
    ((pad M start r (c,t)).isSome = true ↔
      3 * start r ≤ 3*c+t.val ∧ 3*c+t.val < 3 * stop r ∧
      3*c+t.val ≠ 3 * start r + 1) := by
  exact EntryRepair.single_gap M start stop nonempty gapless r c t

theorem pad_budget {R : Type} (M : Matrix R Nat Bool) (start : R → Nat)
    (cells : List (R × Nat)) (k : Nat) :
    RemovalBudget (blocks cells) (fun _ _ => 1) (pad M start) Bool k ↔
      RemovalBudget cells (fun _ _ => 1) M Bool k := by
  exact EntryRepair.pad_budget M start cells k

end EntryRepairChallenge

module
public import Growth.Data
import Mathlib.Tactic
@[expose] public section
namespace LeafGrowth
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def lePow (x i y j : ℕ) : Prop := x^10 * 65^j ≤ y^10 * 65^i
instance (x i y j) : Decidable (lePow x i y j) := inferInstanceAs (Decidable (_ ≤ _ : Prop))

def dominates (a : Weights) (e : ℕ) (b : Row) : Prop :=
  lePow a.h e (coeff b).h b.exp ∧ ∀ s ∈ tracked, lePow (a.val s) e ((coeff b).val s) b.exp
instance (a e b) : Decidable (dominates a e b) := by unfold dominates; infer_instance

theorem transitions : ∀ r ∈ rows, ∀ j ∈ small, ∃ b ∈ rows,
    dominates (extend tracked.toFinset j.d (coeff r)) (r.exp+j.n) b := by decide +kernel

theorem row_caps : ∀ r ∈ rows,
    (32*(coeff r).h)^10 ≤ (49*2080)^10 * 65^r.exp ∧
      ∀ s ∈ tracked, (coeff r).val s ≤ (coeff r).h := by decide +kernel

theorem side_checks : ∀ r ∈ rows, ∀ j ∈ small, ∀ s ∈ j.d, s ≠ 0 →
    weight (coeff r) s ≤ (coeff r).val s := by decide +kernel

end LeafGrowth

import QuartetCompletion.Defs

open scoped BigOperators
noncomputable section
namespace QuartetCompletion

local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem copy_colors_balanced (c : ZMod 3) :
    Fintype.card {q : Fin 4 → ZMod 3 // copyColor q = c} = 27 := by
  sorry

theorem scaffold_colors_balanced (m : ℕ) (c : Fin 3) :
    Fintype.card {i : Fin (3 * m) // scaffoldColor i = c.val} = m := by
  sorry

theorem largest_sector_count (a b c : ℕ) (hab : b ≤ a) (hac : c ≤ a) :
    (a + b + c) * (b + c) ≤ 3 * crossSectorPairs a b c := by
  sorry

theorem affected_copy_count (s w : ℕ) (hs : 1 ≤ s) (hcap : s ≤ w) :
    2 * affectedCopies s w = s * (s - 1) * (3 * w - 2 * s - 2) := by
  sorry

theorem representative_average (cost : Fin 3 → ℕ) :
    (∑ r : Fin 3, roundOneType cost r) = 3 * (∑ r : Fin 3, cost r) := by
  sorry

theorem exact_budget_threshold (v m q missed : ℕ) :
    roundedScore v m q missed ≤ baseline v m q ↔ missed = 0 := by
  sorry

theorem quadratic_taxa_quintic_budget (v m q : ℕ) (hv : 1 ≤ v)
    (hm : m ≤ 27 * v ^ 2 + 3) (hq : q ≤ v.choose 4) :
    3 * v + m ≤ 33 * v ^ 2 ∧ baseline v m q ≤ 600 * v ^ 5 := by
  sorry

end QuartetCompletion

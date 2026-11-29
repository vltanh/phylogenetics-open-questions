module

public import CompatibleOrderings.Main

/-! The Challenge statements, with proofs from the verified library. -/

@[expose] public section

namespace CompatibleOrderingsChallenge

open CompatibleOrderings

theorem labeling_injective (t : Tree) : Function.Injective (labeling t) := by
  exact CompatibleOrderings.labeling_injective t

theorem compatible_iff_unique_code (t : Tree) (p : Tip t ≃ Fin (t.internal + 1)) :
    Compatible t p ↔ ∃! c : Code t, labeling t c = p := by
  exact CompatibleOrderings.compatible_iff_unique_code t p

theorem count_tip : count .tip = 1 := by
  exact CompatibleOrderings.count_tip

theorem count_fork (l r : Tree) :
    count (.fork l r) =
      2 * (l.internal + r.internal).choose l.internal * count l * count r := by
  exact CompatibleOrderings.count_fork l r

theorem count_mul_hooks (t : Tree) :
    count t * hooks t = 2 ^ t.internal * t.internal.factorial := by
  exact CompatibleOrderings.count_mul_hooks t

theorem count_formula (t : Tree) :
    count t = (2 ^ t.internal * t.internal.factorial) / hooks t := by
  exact CompatibleOrderings.count_formula t

theorem perfect_tips (h : ℕ) : (perfect h).internal + 1 = 2 ^ h := by
  exact CompatibleOrderings.perfect_tips h

theorem perfect_hook_bound (h : ℕ) :
    hooks (perfect h) * ((perfect h).internal + 1) ≤ 4 ^ (perfect h).internal := by
  exact CompatibleOrderings.perfect_hook_bound h

theorem perfect_factorial_lower_bound (h : ℕ) :
    ((perfect h).internal + 1).factorial ≤
      2 ^ (perfect h).internal * count (perfect h) := by
  exact CompatibleOrderings.perfect_factorial_lower_bound h

theorem count_le_factorial (t : Tree) : count t ≤ (t.internal + 1).factorial := by
  exact CompatibleOrderings.count_le_factorial t

end CompatibleOrderingsChallenge

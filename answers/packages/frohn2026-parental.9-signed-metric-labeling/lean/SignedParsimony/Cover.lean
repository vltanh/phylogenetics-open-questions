module

public import SignedParsimony.TernaryDefs
public import SignedParsimony.Paths
public import SignedParsimony.Pairs

set_option autoImplicit false

@[expose] public section

namespace SignedParsimony

open Finset Relation
open scoped Classical

lemma entry_eq (E : Energy) (v : ℕ) (a : Color) :
    E.unary v (bit a) = min (E.unary v false) (E.unary v true) + entryCost E v a := by
  unfold entryCost
  cases bit a <;> omega

lemma edge_bound (w : ℤ) (a b : Color) (p : Paths) :
    w * bitGap (bit a) (bit b) ≤ 4 * min w 0 + edgeCost w a b p := by
  unfold edgeCost
  by_cases neg : w < 0
  · rw [ite_eq_left neg,Nat.cast_mul,Int.natCast_natAbs,abs_of_neg neg,min_eq_left neg.le]
    nlinarith only [mul_le_mul_of_nonneg_left (repel_bound a b p) (neg_nonneg.mpr neg.le)]
  have pos := le_of_not_gt neg
  rw [ite_eq_right neg,Nat.cast_mul,Int.natCast_natAbs,abs_of_nonneg pos,min_eq_right pos,
    mul_zero,zero_add]
  exact mul_le_mul_of_nonneg_left (gap_bound a b) pos

lemma edge_best (w : ℤ) (a b : Bool) :
    w * bitGap a b = 4 * min w 0 +
      edgeCost w (paint a) (paint b) (best (paint a) (paint b)) := by
  unfold edgeCost
  by_cases neg : w < 0
  · rw [ite_eq_left neg,Nat.cast_mul,Int.natCast_natAbs,abs_of_neg neg,min_eq_left neg.le,repel_best]
    ring
  have pos := le_of_not_gt neg
  rw [ite_eq_right neg,Nat.cast_mul,Int.natCast_natAbs,abs_of_nonneg pos,min_eq_right pos,
    mul_zero,zero_add,gap_best]

lemma collect_cover (E : Energy) (z : Cover) :
    correction E + coverCost E z =
      E.offset + (∑ v ∈ E.vertices, E.unary v (z.bits v)) +
        ∑ e ∈ E.edges, (4 * min (E.weight e) 0 +
          edgeCost (E.weight e) (z.visible e.1) (z.visible e.2) (z.paths e)) := by
  have entry (v : ℕ) : E.unary v (z.bits v) =
      min (E.unary v false) (E.unary v true) + entryCost E v (z.visible v) :=
    entry_eq _ _ _
  simp only [correction,coverCost,Nat.cast_add,Nat.cast_sum,entry,sum_add_distrib]
  ring

def realize (x : Assignment) : Cover where
  visible := paint ∘ x
  paths := fun e => best (paint (x e.1)) (paint (x e.2))

/-- `thm:ternary` -/
theorem ternary_representation (E : Energy) :
    (∀ z : Cover, E.eval z.bits ≤ correction E + coverCost E z) ∧
    ∀ x : Assignment, ∃ z, z.visible = paint ∘ x ∧ z.bits = x ∧
      E.eval x = correction E + coverCost E z := by
  constructor
  · intro z
    rw [eval_edges,collect_cover]
    exact add_le_add_right (sum_le_sum fun e _ => edge_bound (E.weight e)
      (z.visible e.1) (z.visible e.2) (z.paths e)) _
  intro x
  have hb : (realize x).bits = x := by funext v; exact bit_paint (x v)
  refine ⟨realize x,rfl,hb,?_⟩
  rw [eval_edges,collect_cover,hb]
  congr 1
  exact sum_congr rfl fun e _ => edge_best (E.weight e) (x e.1) (x e.2)

end SignedParsimony

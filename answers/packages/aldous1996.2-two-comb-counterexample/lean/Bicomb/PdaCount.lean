module

public import Bicomb.PdaFiber

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

theorem oddProd_step {n : ℕ} (hn : 0 < n) : oddProd n = oddProd (n-1) * (2*(n:ℝ)-1) := by
  have he := oddProd_succ (n - 1)
  rw [Nat.sub_add_cancel hn, Nat.cast_sub hn, Nat.cast_one] at he
  rw [he]
  ring

/-- The cardinality of the labelled rooted binary tree space is the odd double factorial. -/
theorem trees_card {x : Labels} (hx : x.Nonempty) :
    ((trees x).card : ℝ) = oddProd (x.card - 1) := by
  induction x using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hx).elim
  | @insert i s hi ih =>
    by_cases hs : s.Nonempty
    · have he := trees_insert hs hi (fun _ => (1 : ℝ))
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at he
      rw [he, Finset.card_insert_of_notMem hi, Nat.add_sub_cancel,
        oddProd_step (Finset.card_pos.mpr hs), ← ih hs]
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun _ ht => binary_size (mem_trees.mp ht)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      change ((trees {i}).card : ℝ) = oddProd (({i} : Labels).card - 1)
      rw [
        trees_singleton, Finset.card_singleton, Finset.card_singleton, Nat.sub_self,
        oddProd_zero, Nat.cast_one]

end Bicomb

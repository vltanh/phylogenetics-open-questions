module
public import TreeProjection.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace TreeProjection
open Finset
open scoped Classical

variable {E I : Type} [Fintype I]

theorem decomposition (F : Finset E) (S : I → Finset E) (sub : ∀ i, S i ⊆ F)
    (z : I → ℝ) (a : E → ℝ) :
    (∑ i, z i * cost (S i) a) = ∑ e ∈ F, load S z e * a e := by
  simp only [cost, load, mul_sum, sum_mul, ite_mul, zero_mul]
  rw [sum_comm (s := F)]
  apply sum_congr rfl
  intro i _
  have eq : F.filter (fun e => e ∈ S i) = S i := by
    ext e
    exact mem_filter.trans ⟨And.right, fun h => ⟨sub i h,h⟩⟩
  rw [← sum_filter, eq]

theorem packing (F : Finset E) (S : I → Finset E) (sub : ∀ i, S i ⊆ F)
    (z : I → ℝ) (a : E → ℝ) (L : ℝ) (nn : ∀ e, 0 ≤ a e)
    (cap : ∀ e ∈ F, load S z e ≤ L) :
    (∑ i, z i * cost (S i) a) ≤ L * cost F a := by
  rw [decomposition F S sub, cost, mul_sum]
  exact sum_le_sum fun e he => mul_le_mul_of_nonneg_right (cap e he) (nn e)

theorem exact_cover (F : Finset E) (S : I → Finset E) (sub : ∀ i, S i ⊆ F)
    (z : I → ℝ) (a : E → ℝ) (L : ℝ) (cap : ∀ e ∈ F, load S z e = L) :
    (∑ i, z i * cost (S i) a) = L * cost F a := by
  rw [decomposition F S sub, cost, mul_sum]
  exact sum_congr rfl fun e he => congrArg (· * a e) (cap e he)

theorem upper_cap (z lo x : I → ℝ) (U : ℝ) (nn : ∀ i, 0 ≤ z i)
    (lb : ∀ i, lo i ≤ x i) (total : (∑ i, z i * x i) ≤ U) (i : I) :
    z i * x i ≤ U - Aux lo z i := by
  rw [le_sub_iff_add_le]
  calc
    _ ≤ z i * x i + ∑ j ∈ univ.erase i, z j * x j := by
      exact add_le_add le_rfl (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (lb j) (nn j))
    _ = ∑ j, z j * x j := add_sum_erase univ (fun j => z j * x j) (mem_univ i)
    _ ≤ U := total

theorem cap_choice (z lo x C : I → ℝ) (L B : ℝ) (nn : ∀ i, 0 ≤ z i)
    (lb : ∀ i, lo i ≤ x i) (total : (∑ i, z i * x i) ≤ L*B) (small : ∀ i, x i ≤ B)
    (caps : Caps lo C z L B) (i : I) : x i ≤ C i := by
  rcases caps i with plain | ⟨pos,bound⟩
  · exact (small i).trans plain
  exact le_of_mul_le_mul_left ((upper_cap z lo x (L*B) nn lb total i).trans bound) pos

end TreeProjection

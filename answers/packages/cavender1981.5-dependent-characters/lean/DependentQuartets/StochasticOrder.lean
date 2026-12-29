module
public import DependentQuartets.FiniteLaw
@[expose] public noncomputable section
namespace DependentQuartets
open scoped BigOperators

theorem tail_expansion (f : ℕ → ℝ) (b n : ℕ) (hn : n ≤ b) :
    f n = f 0+∑ d ∈ Finset.range b, if d+1 ≤ n then f (d+1)-f d else 0 := by
  classical
  have filter : (Finset.range b).filter (fun d => d+1 ≤ n) = Finset.range n := by
    ext d
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [← Finset.sum_filter,filter,Finset.sum_range_sub]
  ring

theorem expectation_tail_expansion {α : Type} [Fintype α] (P : Law α) (D : α → ℕ)
    (b : ℕ) (bounded : ∀ x, D x ≤ b) (f : ℕ → ℝ) :
    (∑ x, P.mass x*f (D x)) = f 0+∑ d ∈ Finset.range b,
      (f (d+1)-f d)*(∑ x, if d+1 ≤ D x then P.mass x else 0) := by
  calc
    _ = ∑ x, P.mass x*(f 0+∑ d ∈ Finset.range b, if d+1 ≤ D x then f (d+1)-f d else 0) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [← tail_expansion f b (D x) (bounded x)]
    _ = _ := by
      simp only [mul_add,Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul,P.normalized,one_mul]
      rw [Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro x hx
      split_ifs <;> ring

theorem expectation_le_of_tails {α β : Type} [Fintype α] [Fintype β]
    (P : Law α) (Q : Law β) (D : α → ℕ) (E : β → ℕ) (b : ℕ)
    (boundedD : ∀ x, D x ≤ b) (boundedE : ∀ x, E x ≤ b)
    (tails : ∀ d : ℕ, (∑ x, if d ≤ D x then P.mass x else 0) ≤
      ∑ y, if d ≤ E y then Q.mass y else 0)
    (f : ℕ → ℝ) (mono : Monotone f) :
    (∑ x, P.mass x*f (D x)) ≤ ∑ y, Q.mass y*f (E y) := by
  rw [expectation_tail_expansion P D b boundedD f,expectation_tail_expansion Q E b boundedE f]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro d hd
  exact mul_le_mul_of_nonneg_left (tails (d+1)) (sub_nonneg.mpr (mono (by omega)))

end DependentQuartets

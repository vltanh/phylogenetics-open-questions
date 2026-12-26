module
public import DoubleHits.Conditional
import Mathlib.Tactic
@[expose] public noncomputable section
namespace DoubleHits
open Finset
open scoped Classical

variable {K : Type} [Fintype K]

theorem segment_zero (p : K → ℝ) (D : K → ℕ) (t : ℕ) :
    (∑ x : Fin 0 → K, if (∑ i, D (x i)) = t then ∏ i, p (x i) else 0) =
      if 0 = t then 1 else 0 := by
  simp

theorem segment_succ (p : K → ℝ) (D : K → ℕ) (n t : ℕ) :
    (∑ x : Fin (n+1) → K, if (∑ i, D (x i)) = t then ∏ i, p (x i) else 0) =
      ∑ k, if D k ≤ t then p k *
        ∑ y : Fin n → K, if (∑ i, D (y i)) = t-D k then ∏ i, p (y i) else 0
        else 0 := by
  rw [← Equiv.sum_comp (Fin.consEquiv (n := n) (fun _ => K)), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro k _
  rw [show (if D k ≤ t then p k *
        ∑ y : Fin n → K, if (∑ i, D (y i)) = t-D k then ∏ i, p (y i) else 0 else 0) =
      ∑ y : Fin n → K, if D k ≤ t then p k *
        (if (∑ i, D (y i)) = t-D k then ∏ i, p (y i) else 0) else 0 from
        by split <;> simp_all [mul_sum]]
  apply sum_congr rfl
  intro y _
  simp only [Fin.sum_univ_succ,Fin.prod_univ_succ,Fin.consEquiv_apply,Fin.cons_zero,
    Fin.cons_succ]
  split_ifs <;> first | rfl | omega | simp

theorem segment_mean (p : K → ℝ) (hp : ∑ k, p k = 1) (D : K → ℝ) (n : ℕ) :
    (∑ x : Fin n → K, (∏ i, p (x i)) * ∑ i, D (x i)) = n * avg p D := by
  induction n with
  | zero => simp
  | succ n ih =>
    have mass : (∑ x : Fin n → K, ∏ i, p (x i)) = 1 := by
      rw [← Fintype.prod_sum (κ := fun _ : Fin n => K) (fun _ => p)]
      simp [hp]
    rw [← Equiv.sum_comp (Fin.consEquiv (n := n) (fun _ => K)), Fintype.sum_prod_type]
    simp only [Fin.sum_univ_succ,Fin.prod_univ_succ,Fin.consEquiv_apply,Fin.cons_zero,
      Fin.cons_succ]
    have e (k : K) :
        (∑ y : Fin n → K, p k * (∏ i, p (y i)) * (D k + ∑ i, D (y i))) =
        p k * D k + p k * (n * avg p D) := by
      simp only [mul_add,sum_add_distrib,mul_assoc,← mul_sum,ih,← sum_mul,mass,one_mul]
    simp only [e,sum_add_distrib,← sum_mul,hp,one_mul,Nat.cast_succ,avg]
    ring

end DoubleHits

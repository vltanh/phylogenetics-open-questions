module
public import StretchRates.Marginal
import Mathlib.Tactic
@[expose] public noncomputable section
namespace StretchRates
open Finset
open scoped Classical

variable {I : Type} [Fintype I] {A : Type}

theorem exposure {C : Type} [Fintype A] (w : I → ℝ) (b : ℝ) (hw : Law w)
    (lo : 0 ≤ b) (hi : b ≤ 1) (e : I → C × A → ℝ) (laws : ∀ i c, Law (fun x => e i (c,x))) (n : ℕ) (c : Fin n → C) :
    Law (fun xs : Fin n → A => score w b e (List.ofFn fun k => (c k,xs k))) := by
  let q (xs : List (C × A)) (i : I) := paths w b (xs.map fun x j => e j x) i
  have cons (x : C × A) (xs : List (C × A)) (i : I) :
      q (x :: xs) i = e i x * ∑ j, switch w b i j * q xs j := by
    simp [q,paths]
  have prob (i : I) := switch_law w b hw lo hi i
  have pos (xs : List (C × A)) (i : I) : 0 ≤ q xs i := by
    induction xs generalizing i with
    | nil => simp [q,paths]
    | cons x xs ih =>
      rw [cons]
      exact mul_nonneg ((laws i x.1).1 x.2)
        (sum_nonneg fun j _ => mul_nonneg ((prob i).1 j) (ih j))
  have norm (i : I) : ∑ xs : Fin n → A, q (List.ofFn fun k => (c k,xs k)) i = 1 := by
    induction n generalizing i with
    | zero => simp [q,paths]
    | succ n ih =>
      rw [← (Fin.consEquiv (fun _ : Fin (n+1) => A)).sum_comp
        (fun xs => q (List.ofFn fun k => (c k,xs k)) i),Fintype.sum_prod_type]
      simp only [List.ofFn_succ,Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_zero,Fin.cons_succ,cons]
      rw [sum_comm]
      have h : ∑ x, e i (c 0,x) = 1 := (laws i (c 0)).2
      simp only [← sum_mul,h,one_mul]
      rw [sum_comm]
      simp only [← mul_sum,ih (fun k => c k.succ),mul_one,(prob i).2]
  constructor
  · intro xs
    change 0 ≤ score w b e (List.ofFn fun k => (c k,xs k))
    rw [score,forward_exact]
    exact sum_nonneg fun i _ => mul_nonneg (hw.1 i) (pos _ _)
  · simp only [score,forward_exact,mean]
    rw [sum_comm]
    change ∑ i, ∑ xs : Fin n → A, w i * q (List.ofFn fun k => (c k,xs k)) i = 1
    simp only [← mul_sum,norm,mul_one,hw.2]

end StretchRates

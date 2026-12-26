module
public import StretchRates.Segments
import Mathlib.Tactic
@[expose] public noncomputable section
namespace StretchRates
open Finset
open scoped Classical

variable {I : Type} [Fintype I] {A : Type}

theorem mixture [Fintype A] (w : I → ℝ) (e : I → A → ℝ)
    (hw : Law w) (laws : ∀ i, Law (e i)) : Law (fun x => ∑ i, w i * e i x) := by
  constructor
  · intro x
    exact sum_nonneg fun i _ => mul_nonneg (hw.1 i) ((laws i).1 x)
  · rw [sum_comm]
    simpa only [← mul_sum,fun i => (laws i).2,mul_one] using hw.2

theorem branches [Fintype A] {B : Type} [Fintype B] (e : A → ℝ) (f : B → ℝ)
    (a : Law e) (b : Law f) : Law (fun x : A × B => e x.1 * f x.2) := by
  constructor
  · exact fun x => mul_nonneg (a.1 _) (b.1 _)
  · rw [Fintype.sum_prod_type]
    simp only [← mul_sum,b.2,mul_one,a.2]

theorem projection [Fintype A] (w : I → ℝ) (b : ℝ)
    (e : I → A → ℝ) (n : ℕ) (h : Fin n → A → ℝ) :
    ∑ xs : Fin n → A, score w b e (List.ofFn xs) * ∏ k, h k (xs k) =
      mean w (paths w b (List.ofFn fun k i => ∑ a, e i a * h k a)) := by
  let q (xs : List A) (i : I) := paths w b (xs.map fun x j => e j x) i
  have cons (x : A) (xs : List A) (i : I) :
      q (x :: xs) i = e i x * ∑ j, switch w b i j * q xs j := by
    simp [q,paths]
  have norm (i : I) :
      ∑ xs : Fin n → A, q (List.ofFn xs) i * ∏ k, h k (xs k) =
        paths w b (List.ofFn fun k j => ∑ a, e j a * h k a) i := by
    induction n generalizing i with
    | zero => simp [q,paths]
    | succ n ih =>
      rw [← (Fin.consEquiv (fun _ : Fin (n+1) => A)).sum_comp
        (fun xs => q (List.ofFn xs) i * ∏ k, h k (xs k)),Fintype.sum_prod_type]
      simp only [List.ofFn_succ,Fin.consEquiv,Equiv.coe_fn_mk,Fin.prod_univ_succ,
        Fin.cons_zero,Fin.cons_succ,cons,paths]
      simp_rw [mul_mul_mul_comm (e i _) _ (h 0 _),← mul_sum]
      rw [← sum_mul]
      congr 1
      simp only [sum_mul]
      rw [sum_comm]
      simp only [mul_assoc,← mul_sum]
      exact sum_congr rfl fun j _ => congrArg _ (ih (fun k => h k.succ) j)
  simp only [score,forward_exact,mean,sum_mul]
  rw [sum_comm]
  simp only [mul_assoc,← mul_sum]
  exact sum_congr rfl fun i _ => congrArg _ (norm i)

end StretchRates

module
public import StretchRates.Forward
import Mathlib.Tactic
@[expose] public noncomputable section
namespace StretchRates
open Finset
open scoped Classical

variable {I : Type} [Fintype I] {A : Type}

theorem normalized [Fintype A] (w : I → ℝ) (b : ℝ) (hw : Law w)
    (lo : 0 ≤ b) (hi : b ≤ 1) (e : I → A → ℝ) (laws : ∀ i, Law (e i)) (n : ℕ) :
    Law (fun xs : Fin n → A => score w b e (List.ofFn xs)) := by
  let q (xs : List A) (i : I) := paths w b (xs.map fun x j => e j x) i
  have cons (x : A) (xs : List A) (i : I) :
      q (x :: xs) i = e i x * ∑ j, switch w b i j * q xs j := by
    simp [q,paths]
  have prob (i : I) := switch_law w b hw lo hi i
  have pos (xs : List A) (i : I) : 0 ≤ q xs i := by
    induction xs generalizing i with
    | nil => simp [q,paths]
    | cons x xs ih =>
      rw [cons]
      exact mul_nonneg ((laws i).1 x)
        (sum_nonneg fun j _ => mul_nonneg ((prob i).1 j) (ih j))
  have norm (i : I) : ∑ xs : Fin n → A, q (List.ofFn xs) i = 1 := by
    induction n generalizing i with
    | zero => simp [q,paths]
    | succ n ih =>
      rw [← (Fin.consEquiv (fun _ : Fin (n+1) => A)).sum_comp
        (fun xs => q (List.ofFn xs) i),Fintype.sum_prod_type]
      simp only [List.ofFn_succ,Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_zero,Fin.cons_succ,cons]
      rw [sum_comm]
      simp only [← sum_mul,(laws i).2,one_mul]
      rw [sum_comm]
      simp only [← mul_sum,ih,mul_one,(prob i).2]
  constructor
  · intro xs
    change 0 ≤ score w b e (List.ofFn xs)
    rw [score,forward_exact]
    exact sum_nonneg fun i _ => mul_nonneg (hw.1 i) (pos _ _)
  · simp only [score,forward_exact,mean]
    rw [sum_comm]
    change ∑ i, ∑ xs : Fin n → A, w i * q (List.ofFn xs) i = 1
    simp only [← mul_sum,norm,mul_one,hw.2]

theorem maximum {X : Type} [TopologicalSpace X] (S : Set X)
    (compact : IsCompact S) (live : S.Nonempty)
    (w : X → I → ℝ) (b : X → ℝ) (e : X → I → A → ℝ)
    (cw : ∀ i, ContinuousOn (fun t => w t i) S) (cb : ContinuousOn b S)
    (ce : ∀ i a, ContinuousOn (fun t => e t i a) S) (xs : List A) :
    ∃ t ∈ S, ∀ u ∈ S, score (w u) (b u) (e u) xs ≤ score (w t) (b t) (e t) xs := by
  have tr (i j : I) : ContinuousOn (fun t => switch (w t) (b t) i j) S := by
    unfold switch
    apply ContinuousOn.add
    · by_cases h : i = j
      · simpa [h] using cb
      · simp [h,continuousOn_const]
    · exact (continuousOn_const.sub cb).mul (cw j)
  have step (i : I) :
      ContinuousOn (fun t => paths (w t) (b t) (xs.map fun x j => e t j x) i) S := by
    induction xs generalizing i with
    | nil => simpa [paths] using (continuousOn_const (c := (1 : ℝ)) (s := S))
    | cons x xs ih =>
      simp only [List.map_cons,paths]
      exact (ce i x).mul (continuousOn_finsetSum _ fun j _ => (tr i j).mul (ih j))
  have cont : ContinuousOn (fun t => score (w t) (b t) (e t) xs) S := by
    simp only [score,forward_exact,mean]
    exact continuousOn_finsetSum _ fun i _ => (cw i).mul (step i)
  exact compact.exists_isMaxOn live cont

end StretchRates

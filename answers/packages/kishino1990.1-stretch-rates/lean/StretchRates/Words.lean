module
public import StretchRates.Identify
import Mathlib.Tactic
@[expose] public noncomputable section
namespace StretchRates
open Finset
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J]

def weighted (w p : I → ℝ) (b : ℝ) (xs : List Bool) (k : ℕ) :=
  ∑ i, w i * p i ^ k * paths w b (xs.map fun x j => observe p j x) i

theorem split_word (w p : I → ℝ) (b : ℝ) (x : Bool) (xs : List Bool) (k : ℕ) :
    weighted w p b (x :: xs) k =
      (if x then 0 else b * weighted w p b xs k +
         (1-b) * weighted w p b xs 0 * moment w p k) +
      (if x then 1 else -1) * (b * weighted w p b xs (k+1) +
         (1-b) * weighted w p b xs 0 * moment w p (k+1)) := by
  let P := paths w b (xs.map fun x j => observe p j x)
  have eq : weighted w p b xs 0 = mean w P := by simp [weighted,mean,P]
  rw [eq]
  let m := mean w P
  rw [weighted,List.map_cons]
  simp only [paths,predict]
  change ∑ i, w i * p i ^ k * (observe p i x * (b * P i + (1-b) * m)) = _
  have factor (k : ℕ) : b * weighted w p b xs k + (1-b) * mean w P * moment w p k =
      ∑ i, w i * p i ^ k * (b * P i + (1-b) * m) := by
    rw [weighted,moment]
    change b * (∑ i, w i * p i ^ k * P i) + (1-b)*m*(∑ i, w i*p i^k) = _
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change b * (w i * p i ^ k * P i) + (1-b)*m*(w i*p i^k) = _
    ring
  rw [factor,factor]
  cases x
  · simp only [observe,Bool.false_eq_true,ite_false,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  · simp only [observe,ite_true,one_mul,zero_add]
    exact sum_congr rfl fun i _ => by ring

theorem words (w p : I → ℝ) (v q : J → ℝ) (b : ℝ) (N : ℕ)
    (same : ∀ k ≤ N, moment w p k = moment v q k) (xs : List Bool)
    (short : xs.length ≤ N) :
    score w b (observe p) xs = score v b (observe q) xs := by
  have aux (k : ℕ) (hk : xs.length + k ≤ N) :
      weighted w p b xs k = weighted v q b xs k := by
    induction xs generalizing k with
    | nil =>
      have e := same k (by simpa using hk)
      simpa [weighted,moment,mean,paths] using e
    | cons x xs ih =>
      rw [List.length_cons] at hk
      have small : xs.length ≤ N := by omega
      rw [split_word,split_word,ih small k (by omega),ih small 0 (by omega),
        ih small (k+1) (by omega),same k (by omega),same _ (by omega)]
  simpa [weighted,score,forward_exact,mean] using aux 0 (by omega)

open Polynomial in
theorem signed {L : Type} [DecidableEq L] (S : Finset L) (z : L → ℝ)
    (unique : Set.InjOn z S) (k : ℕ) (short : k + 1 < S.card) :
    ∑ i ∈ S, z i ^ k / ∏ j ∈ S.erase i, (z i-z j) = 0 := by
  have h := Lagrange.coeff_eq_sum unique (P := X^k)
    (by rw [degree_X_pow]; exact_mod_cast (show k < S.card by omega))
  rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_X_pow]; omega)] at h
  simpa using h.symm

end StretchRates

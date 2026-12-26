module
public import TreeChoice.Sites
import Mathlib.Tactic
@[expose] public noncomputable section
namespace TreeChoice
open Finset
open scoped Classical

variable {n : ℕ} {L : Type}

theorem binary_metric : genuine (fun x y : Fin n → Bool => (binary x y : ℝ)) := by
  refine ⟨fun _ _ => Nat.cast_nonneg _, ?_, ?_, ?_⟩
  · intro x y
    rw [Nat.cast_eq_zero]
    constructor
    · intro h
      funext i
      have e := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h i (mem_univ i)
      simpa [bitCost] using e
    · rintro rfl
      simp [binary, bitCost]
  · intro x y
    simp [binary, bitCost, eq_comm]
  · intro x y z
    have tri : ∀ a b c, bitCost a c ≤ bitCost a b + bitCost b c := by decide
    have h : binary x z ≤ binary x y + binary y z := by
      unfold binary
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro i _
      rw [← mul_add]
      exact Nat.mul_le_mul_left _ (tri _ _ _)
    simpa only [Nat.cast_add] using (Nat.cast_le (α := ℝ)).mpr h

theorem positional (x y u v : Fin n → Bool) (eq : binary x y = binary u v) :
    ∀ i, bitCost (x i) (y i) = bitCost (u i) (v i) := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    have expand (a b : Fin (n+1) → Bool) : binary a b = bitCost (a 0) (b 0) +
        2 * binary (fun i : Fin n => a i.succ) (fun i => b i.succ) := by
      unfold binary
      rw [Fin.sum_univ_succ, mul_sum]
      simp [pow_succ', mul_assoc]
    rw [expand, expand u v] at eq
    have small : ∀ a b, bitCost a b ≤ 1 := by decide
    have xl := small (x 0) (y 0)
    have ul := small (u 0) (v 0)
    intro i
    cases i using Fin.cases with
    | zero => omega
    | succ i =>
      exact ih (fun j => x j.succ) (fun j => y j.succ)
        (fun j => u j.succ) (fun j => v j.succ) (by omega) i

theorem complement (x y : L → Fin n → Bool) (a : L)
    (eq : ∀ i j, binary (x i) (x j) = binary (y i) (y j)) :
    ∀ k, (∀ i, y i k = x i k) ∨ (∀ i, y i k = !(x i k)) := by
  have same : ∀ b c d e, bitCost b c = bitCost d e → d = b → e = c := by decide
  have flip : ∀ b c d e, bitCost b c = bitCost d e → d ≠ b → e = !c := by decide
  intro k
  have h (i : L) := positional _ _ _ _ (eq a i) k
  by_cases ha : y a k = x a k
  · exact Or.inl fun i => same _ _ _ _ (h i) ha
  · exact Or.inr fun i => flip _ _ _ _ (h i) ha

end TreeChoice

module
public import FairLCS.Walsh
import Mathlib.Tactic
@[expose] public noncomputable section
namespace FairLCS
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι]

theorem diag (f : Cube ι → ℝ) (i : ι) : row f i i = 0 := by
  unfold row
  simp only [grad, mul_right_comm (sgn _ _), ← sq, sgn_sq, one_mul, av_sub, av_turn,
    sub_self]

theorem pairCoef (f : Cube ι → ℝ) {i k : ι} (h : i ≠ k) :
    row f i k = 2 * coef f {i,k} := by
  have eq := flip_coef f i {i,k}
  rw [ite_eq_left (by simp)] at eq
  rw [← eq]
  unfold coef row
  apply av_eq
  intro x
  simp [grad, walsh, h]
  ring

theorem symmRow (f : Cube ι → ℝ) (i k : ι) : row f i k = row f k i := by
  by_cases h : i = k
  · rw [h]
  rw [pairCoef f h, pairCoef f (Ne.symm h), pair_comm]

theorem levelTwo (f : Cube ι → ℝ) (i : ι) :
    energy (row f i) = ∑ s : Finset ι,
      if i ∈ s then (if s.card = 2 then 4 * coef f s ^ 2 else 0) else 0 := by
  unfold energy
  rw [← add_sum_erase _ _ (mem_univ i), diag, zero_pow (by decide : 2 ≠ 0), zero_add]
  have aux : ∀ s : Finset ι, (if i ∈ s then (if s.card = 2 then 4 * coef f s ^ 2 else 0)
      else 0) = if i ∈ s ∧ s.card = 2 then 4 * coef f s ^ 2 else 0 := by
    intro s
    simp [ite_and]
  simp_rw [aux, ← sum_filter]
  refine sum_bij (fun k _ => {i,k}) ?_ ?_ ?_ ?_
  · intro k hk
    have ne := (mem_erase.mp hk).1.symm
    simp [ne]
  · intro a ha b _ eq
    have mem : a ∈ ({i,b} : Finset ι) := eq ▸ (by simp : a ∈ ({i,a} : Finset ι))
    exact mem_singleton.mp ((mem_insert.mp mem).resolve_left (mem_erase.mp ha).1)
  · intro s hs
    obtain ⟨_, hi, hc⟩ := mem_filter.mp hs
    obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp hc
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact ⟨b, by simp [ne.symm], rfl⟩
    · exact ⟨a, by simp [ne], pair_comm _ _⟩
  · intro k hk
    rw [pairCoef f (mem_erase.mp hk).1.symm]
    ring

theorem spectral (f : Cube ι → ℝ) (even : ∀ x, f (neg x) = f x) :
    16 * variance f + (∑ i, flat f i) + (∑ i, gap f i) ≤ 2 * Fintype.card ι := by
  have h : 16 * variance f ≤ ∑ i, (av (fun x => (grad f i x)^2) + energy (row f i)) := by
    rw [centered, mul_sum]
    simp only [flip_energy, levelTwo, ← sum_add_distrib]
    rw [sum_comm (s := univ) (t := univ) (f := fun i (s : Finset ι) =>
      (if i ∈ s then 4 * coef f s ^ 2 else 0) +
      (if i ∈ s then (if s.card = 2 then 4 * coef f s ^ 2 else 0) else 0))]
    apply sum_le_sum
    intro s _
    simp only [ite_add_ite, add_zero, ← sum_filter, filter_mem_eq_inter, univ_inter,
      sum_const, nsmul_eq_mul]
    by_cases e : s = ∅
    · simp [e]
    rw [ite_eq_right e]
    by_cases two : s.card = 2
    · rw [two]
      norm_num
      linarith
    rw [ite_eq_right two, add_zero]
    by_cases four : 4 ≤ s.card
    · have ge : (4 : ℝ) ≤ s.card := by exact_mod_cast four
      nlinarith [mul_nonneg (sub_nonneg.mpr ge) (sq_nonneg (coef f s))]
    have pos := card_pos.mpr (ne_empty_iff_nonempty.mp e)
    have odd : Odd s.card := by
      rcases (show s.card = 1 ∨ s.card = 3 by omega) with a | a <;> rw [a] <;> decide
    simp [noOdd f even s odd]
  simp only [gap, flat, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  rw [sum_add_distrib] at h
  linarith

end FairLCS

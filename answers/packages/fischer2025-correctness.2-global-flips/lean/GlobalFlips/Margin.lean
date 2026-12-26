module
public import GlobalFlips.Sum
import Mathlib.Tactic
@[expose] public noncomputable section
namespace GlobalFlips
open Finset
open scoped Classical

variable {X : Type*} [Fintype X] {n : ℕ} {F : Fin n → Equiv.Perm X} {t s : X → ℤ}

theorem difference (H : Pair F t s) (k : ℕ) :
    mass t s k - ∑ j ∈ range k, mass t s j ≤ gap t s k := by
  have pt (x : X) :
      gain t s k x - (∑ j ∈ range k, gain t s j x) ≤
      (if t x = k then s x - t x else 0) + (max (k - s x) 0 - max (k - t x) 0) := by
    have ht := H.left.pos x
    have hsum : 0 ≤ ∑ j ∈ range k, gain t s j x := by
      refine sum_nonneg fun i _ => ?_
      unfold gain
      split <;> omega
    by_cases h : t x < k
    · have b : gain t s (t x).toNat x ≤ ∑ j ∈ range k, gain t s j x := by
        refine single_le_sum (f := fun j : ℕ => gain t s j x) ?_ (mem_range.mpr (by omega))
        intro i _
        unfold gain
        split <;> omega
      rw [Int.toNat_of_nonneg ht] at b
      simp only [gain, ↓reduceIte, h.ne] at b ⊢
      omega
    · by_cases he : t x = k
      · rw [gain, ite_eq_left he, ite_eq_left he]
        omega
      · rw [gain, ite_eq_right he, ite_eq_right he]
        omega
  have q := sum_le_sum (s := univ) fun x _ => pt x
  rw [sum_sub_distrib, sum_comm (f := fun x (j : ℕ) => gain t s j x), sum_add_distrib,
    sum_sub_distrib, ← shortfall, ← shortfall, H.equal, sub_self, add_zero] at q
  exact q

theorem initial (H : Pair F t s) : mass t s 0 = 0 ∧ 0 < mass t s 1 := by
  constructor
  · refine sum_eq_zero fun x _ => ?_
    by_cases h : t x = 0
    · simp [gain, h, H.base x h]
    · simp [gain, h]
  · obtain ⟨x, a, b⟩ := H.split
    apply lt_of_lt_of_le (b := gain t s 1 x)
    · simp [gain, a]; omega
    · refine single_le_sum (f := gain t s 1) ?_ (mem_univ x)
      intro i _
      unfold gain
      split <;> omega

theorem growth (H : Pair F t s) (k : ℕ) (hk : 1 ≤ k)
    (hn : 25*k + 1 ≤ 3*n) :
    2 * mass t s (k-1 : ℤ) ≤ mass t s k ∧
    (∑ i ∈ range k, mass t s i) < mass t s k := by
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨hz,hp⟩ := initial H
    simp [hz, hp.le, hp]
  | succ k hk ih =>
    obtain ⟨prev, pos⟩ := ih (by omega)
    have L : 0 ≤ mass t s k := sum_nonneg fun x _ => by unfold gain; split <;> omega
    have A : 12 * (k+1 : ℤ) + (k+2) ≤ 3 * ((n:ℤ) - 4*k - 4) := by omega
    have R := recurrence H k (by omega)
    have q : 2 * mass t s k ≤ mass t s ((k:ℤ)+1) := by
      apply le_of_mul_le_mul_left _ (show (0 : ℤ) < 6 * (k+1) by omega)
      linarith only [R, mul_le_mul_of_nonneg_right A L,
        mul_le_mul_of_nonneg_left prev (show (0:ℤ) ≤ k+2 by omega)]
    rw [sum_range_succ, Nat.cast_succ, add_sub_cancel_right]
    exact ⟨q, by omega⟩

theorem globalBound (H : Pair F t s) (k : ℕ) (hk : 1 ≤ k)
    (hn : 25*k + 1 ≤ 3*n) : 0 < gap t s k := by
  exact (sub_pos.mpr (growth H k hk hn).2).trans_le (difference H k)

end GlobalFlips

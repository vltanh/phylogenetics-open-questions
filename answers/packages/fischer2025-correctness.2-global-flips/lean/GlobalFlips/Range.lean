module
public import GlobalFlips.Two
import Mathlib.Tactic
@[expose] public noncomputable section
namespace GlobalFlips
open Finset
open scoped Classical

variable {X : Type*} [Fintype X] {n : ℕ} {F : Fin n → Equiv.Perm X} {w t s : X → ℤ}

theorem scoreOne (H : Pair F t s) : 0 < gap t s 1 := by
  have d := difference H 1
  simpa only [Nat.cast_one] using
    (show (0:ℤ) < gap t s (↑(1:ℕ)) from lt_of_lt_of_le
      (by simpa [(initial H).1] using (initial H).2) d)

theorem scoreThree (H : Pair F t s) (hn : 21 ≤ n) : 0 < gap t s 3 := by
  obtain ⟨z,p⟩ := initial H
  have a := recurrence H 1 (by decide)
  have b := recurrence H 2 (by decide)
  have d := difference H 3
  norm_num [sum_range_succ] at a b d
  have h : (21:ℤ) ≤ n := by omega
  have u : 13 * mass t s 1 ≤ 4 * mass t s 2 := by
    nlinarith [mul_le_mul_of_nonneg_right h p.le]
  have q : 0 ≤ mass t s 2 := by omega
  nlinarith [mul_le_mul_of_nonneg_right h q]

theorem twenty (H : Pair F t s) (k : ℕ) (hk : 1 ≤ k) (hn : 20*k ≤ n) :
    0 < gap t s k := by
  exact globalBound H k hk (by omega)

theorem fischer (H : Input F w t s) (k : ℕ) (hk : 1 ≤ k)
    (b : 9*k < n + 11)
    (sq : 9*(k:ℤ)^2 - 22*k + 17 < ((n:ℤ) - 9*k + 11)^2) :
    0 < gap t s k := by
  have q := pairData H
  by_cases a : k = 1
  · subst k
    exact scoreOne q
  by_cases c : k = 2
  · subst k
    exact scoreTwo H (by
      by_contra! h
      have e : n = 8 := by omega
      rw [e] at sq
      norm_num at sq)
  by_cases d : k = 3
  · subst k
    exact scoreThree q (by
      by_contra! h
      have e : 0 ≤ (n:ℤ) - 9*3 + 11 := by omega
      have f : (n:ℤ) - 9*3 + 11 ≤ 4 := by omega
      norm_num at sq
      nlinarith)
  have hn : 12*k ≤ n + 14 := by
    by_contra! h
    have r : 0 ≤ (n:ℤ) - 9*k + 11 := by omega
    have u : (n:ℤ) - 9*k + 11 ≤ 3*(k:ℤ) - 4 := by omega
    nlinarith [sq_le_sq₀ r (show 0 ≤ 3*(k:ℤ) - 4 by omega) |>.mpr u]
  exact globalBound q k hk (by omega)

end GlobalFlips

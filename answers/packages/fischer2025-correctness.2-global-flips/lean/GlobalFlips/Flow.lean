module
public import GlobalFlips.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace GlobalFlips
open Finset
open scoped Classical

variable {X : Type*} {n : ℕ} {F : Fin n → Equiv.Perm X} {t s : X → ℤ}

theorem lowerSlope (T : Profile F t) (S : Profile F s) (j : ℤ) (x : X)
    (hx : t x = j ∧ j < s x) (b : ℤ) (hb : b ≤ ∑ i, change F t x i) :
    (n:ℤ) - 4 * s x + b * (s x - j - 1) ≤ ∑ i, upstream t s j x (F i x) := by
  have h : (∑ i, (change F s x i + change F t x i * (s x - j - 1))) ≤
      ∑ i, upstream t s j x (F i x) := by
    refine sum_le_sum fun i _ => ?_
    have ht := T.lip x i
    unfold change at *
    simp only [upstream, ite_eq_left hx]
    split
    · have hh : t (F i x) - t x = 1 := by omega
      rw [hh, one_mul]
    · have hh : t (F i x) - t x ≤ 0 := by omega
      exact add_le_add le_rfl (mul_nonpos_of_nonpos_of_nonneg hh (show 0 ≤ s x - j - 1 by omega))
  rw [sum_add_distrib, ← sum_mul] at h
  have a := mul_le_mul_of_nonneg_right hb (show 0 ≤ s x - j - 1 by omega)
  exact (add_le_add (S.drift x) a).trans h

theorem lower (T : Profile F t) (S : Profile F s) (j : ℤ) (x : X) :
    (n - 4 * j - 4 : ℤ) * gain t s j x ≤ ∑ i, upstream t s j x (F i x) := by
  by_cases hx : t x = j ∧ j < s x
  · have b := lowerSlope T S j x hx _ (T.drift x)
    rw [gain, ite_eq_left hx.1, max_eq_left (by omega)]
    apply le_trans _ b
    rw [hx.1]
    exact le_of_eq (by ring)
  · have hh : gain t s j x = 0 := by unfold gain; split <;> omega
    simp [hh, upstream, hx]

theorem localFlow (T : Profile F t) (S : Profile F s) (j : ℤ) (x : X) (i : Fin n) :
    upstream t s j x (F i x) ≤
      (if t x - t (F i x) = -1 then gain t s (j+1) (F i x) else 0) +
      reversal t s j (F i x) x +
      (if t x = t (F i x) then gain t s j (F i x) - gain t s j x else 0) := by
  have ht := T.lip x i
  have hs := S.lip x i
  unfold change at *
  simp only [upstream, reversal, gain]
  split_ifs <;> omega

theorem reverseCost (S : Profile F s) (j : ℤ) (hj : 1 ≤ j) (x : X) :
    3 * ∑ i, reversal t s j x (F i x) ≤ 2 * (j+2) * gain t s (j-1) x := by
  by_cases h : t x = j - 1 ∧ j + 2 ≤ s x
  · have he : (∑ i, reversal t s j x (F i x)) = falls F s x := by
      simp only [reversal, h.1, h.2, true_and, falls, change]
      rfl
    rw [he, gain, ite_eq_left h.1, max_eq_left (by omega)]
    have hh := S.cap x
    rw [h.1]
    nlinarith [mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr h.2)]
  · have he : (∑ i, reversal t s j x (F i x)) = 0 := by
      exact sum_eq_zero fun i _ => ite_eq_right (by tauto)
    rw [he, mul_zero]
    unfold gain
    split <;> positivity

end GlobalFlips

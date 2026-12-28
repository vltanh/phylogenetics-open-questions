module
public import LinkedNeutrality.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LinkedNeutrality
open Finset
open scoped Classical

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]

private theorem odds_den (B a : ℝ) (hb : 1 ≤ B) (ha : 0 ≤ a) : 0 < B^2*a + 1 - a := by
  have h : 1 ≤ B^2 := one_le_pow₀ hb
  linarith [mul_le_mul_of_nonneg_right h ha]

theorem transform (B a : ℝ) (hb : 1 ≤ B) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    oddsMap B a - a ≤ (B-1)/(B+1) := by
  have pos : 0 < B+1 := by linarith
  rw [oddsMap, sub_le_iff_le_add, div_le_iff₀ (odds_den B a hb ha.1)]
  field_simp
  linear_combination mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg (a*(B+1)-1))

theorem tight (B : ℝ) (hb : 1 ≤ B) :
    oddsMap B (1/(B+1)) - 1/(B+1) = (B-1)/(B+1) := by
  have pos : 0 < B+1 := by linarith
  rw [oddsMap, sub_eq_iff_eq_add, div_eq_iff (odds_den B (1/(B+1)) hb (by positivity)).ne']
  field_simp
  ring

theorem invert (B α : ℝ) (hb : 1 ≤ B) (ha : α ∈ Set.Icc (0:ℝ) 1) :
    allowance B α ∈ Set.Icc (0:ℝ) α ∧ oddsMap B (allowance B α) = α := by
  have large : 1 ≤ α + B^2*(1-α) := by
    have h : 1 ≤ B^2 := one_le_pow₀ hb
    linarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr ha.2)]
  have pos : 0 < α + B^2*(1-α) := zero_lt_one.trans_le large
  have nn : 0 ≤ allowance B α := div_nonneg ha.1 pos.le
  refine ⟨⟨nn, div_le_self ha.1 large⟩, ?_⟩
  rw [oddsMap, div_eq_iff (odds_den B _ hb nn).ne']
  unfold allowance
  field_simp
  ring

theorem odds (p q f : X → ℝ) (B a : ℝ) (hb : 1 ≤ B) (hf : rule f)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (cmp : factorBound p q B)
    (level : mean p f ≤ a * total p) :
    mean q f ≤ oddsMap B a * total q := by
  have hit : mean q f ≤ B * mean p f := by
    unfold mean
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (cmp x).2.2 (hf x).1
  have miss : total p - mean p f ≤ B * (total q - mean q f) := by
    unfold total mean
    rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
    apply sum_le_sum
    intro x _
    linear_combination mul_le_mul_of_nonneg_right (cmp x).2.1 (sub_nonneg.mpr (hf x).2)
  have hlevel : (1-a) * mean p f ≤ a * (total p - mean p f) := by linarith
  have nn : 0 ≤ B := zero_le_one.trans hb
  have h : (1-a) * mean q f ≤ B^2 * a * (total q - mean q f) := calc
    (1-a) * mean q f ≤ (1-a) * (B * mean p f) :=
      mul_le_mul_of_nonneg_left hit (sub_nonneg.mpr ha.2)
    _ = B * ((1-a) * mean p f) := by ring
    _ ≤ B * (a * (total p - mean p f)) := mul_le_mul_of_nonneg_left hlevel nn
    _ ≤ B * (a * (B * (total q - mean q f))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left miss ha.1) nn
    _ = B^2 * a * (total q - mean q f) := by ring
  rw [oddsMap, div_mul_eq_mul_div, le_div_iff₀ (odds_den B a hb ha.1)]
  linarith only [h]

end LinkedNeutrality

module
public import LinkedNeutrality.Envelope
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LinkedNeutrality
open Finset
open scoped Classical

private theorem grouped_pos (f u r : ℝ) (hf : 0 ≤ f) (hf' : f ≤ 1)
    (hu : 0 < u) (hu' : u < 1) (hr : 0 ≤ r) (hr' : r < 1) :
    0 < grouped both f u r := by
  have hpos : 0 < 1-u := by linarith
  have hrp : 0 < 1-r := by linarith
  have hnf : 0 ≤ 1-f := by linarith
  have a (g : ℝ) (hg : 0 ≤ g) (hg' : g ≤ 1) : 0 < sameBits g u r := by
    unfold sameBits
    have t : 0 ≤ 1-g := by linarith
    rcases hg.eq_or_lt with h|h
    · subst g
      simp only [zero_mul, sub_zero, one_mul, zero_add]
      positivity
    · positivity
  have h1 : 0 < sameBits f u r := a f hf hf'
  have h2 : 0 < sameBits (1-f) u r := a _ hnf (by linarith)
  have h3 : 0 < offBits f u r := by
    have h4 : 0 ≤ margin f u := by unfold margin; positivity
    have h5 : 0 ≤ 1-margin f u := by
      unfold margin
      nlinarith [mul_nonneg hf hu.le,mul_nonneg hnf hpos.le]
    unfold offBits
    positivity
  simp only [grouped,both,endPair,sidePair]
  positivity

theorem positive_event (m : ℕ) (u r : ℝ) (hm : 0 < m)
    (hu : 0 < u) (hu' : u < 1) (hr : 0 ≤ r) (hr' : r < 1) :
    0 < sampleTwo both m u r := by
  apply sum_pos _ (nonempty_range_iff.mpr (by omega))
  intro i hi
  have le : i ≤ m := by simp only [mem_range] at hi; omega
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have ok : (i:ℝ)/m ≤ 1 := (div_le_one hm').mpr (by exact_mod_cast le)
  have h := grouped_pos ((i:ℝ)/m) u r (by positivity) ok hu hu' hr hr'
  have hc : 0 < Nat.choose m i := Nat.choose_pos le
  positivity

theorem worst_case (m : ℕ) (u r : ℝ) (hm : m = 2 ∨ m = 3)
    (hu : u ∈ Set.Icc (1/16:ℝ) (1/8)) (hr : r ∈ Set.Icc (1/8:ℝ) (1/2)) :
    high m u r ≤ high 3 (1/8) (1/2) := by
  have hp := positive_event m u r (by omega) (by linarith [hu.1]) (by linarith [hu.2])
    (by linarith [hr.1]) (by linarith [hr.2])
  rw [crossing_value,high,div_le_div_iff₀ hp (by norm_num)]
  linarith only [rectangle_bound m u r hm hu hr]

end LinkedNeutrality

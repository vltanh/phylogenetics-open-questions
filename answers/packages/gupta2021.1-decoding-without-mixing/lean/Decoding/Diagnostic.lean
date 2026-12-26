module
public import Decoding.DiagnosticsDef

@[expose] public noncomputable section

namespace Decoding

theorem pulseThreshold (s j : ℕ) (hj : j < 4*s) :
    (1 : ℝ)/(100*(20*s)) < (20*(s : ℝ)-5*j)/(20*s-j) := by
  have hs : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have h : (j : ℝ) + 1 ≤ 4*s := by exact_mod_cast hj
  have num : 5 ≤ 20*(s : ℝ) - 5*j := by linarith
  apply (div_lt_div_iff₀ (by positivity) (by linarith)).mpr
  linarith [mul_le_mul_of_nonneg_right num hs.le, Nat.cast_nonneg (α := ℝ) j]

theorem pulseZero (s : ℕ) : (20*(s : ℝ)-5*(4*s))/(20*s-4*s) = 0 := by
  rw [show 20*(s : ℝ)-5*(4*s) = 0 by ring, zero_div]

private lemma pulse_sum (s : ℕ) (pos : 1 ≤ s) :
    (∑ j ∈ Finset.Ico 1 (4*s), (20*(s : ℝ) - 5*j)) = 10*s*(4*s-1) := by
  have h : 1 ≤ 4*s := by omega
  have hs := congrArg (Nat.cast : ℕ → ℝ) (Finset.sum_range_id_mul_two (4*s))
  rw [Nat.cast_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_sub h] at hs
  push_cast at hs
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub h,
    ← Finset.mul_sum, Finset.sum_Ico_eq_sub _ h]
  simp
  linarith

theorem pulseBounds (s : ℕ) (pos : 1 ≤ s) :
    4*(s : ℝ) < pulseTime s ∧ pulseTime s < 5*s - 1/4 := by
  have hs : 0 < (s : ℝ) := by exact_mod_cast pos
  have ne : (Finset.Ico 1 (4*s)).Nonempty := Finset.nonempty_Ico.mpr (by omega)
  have point (j : ℕ) (hj : j ∈ Finset.Ico 1 (4*s)) :
      (20*(s : ℝ)-5*j)/(20*s) < (20*(s : ℝ)-5*j)/(20*s-j) ∧
      (20*(s : ℝ)-5*j)/(20*s-j) < (20*(s : ℝ)-5*j)/(16*s) := by
    obtain ⟨hj1,hj4⟩ := Finset.mem_Ico.mp hj
    have h1 : 1 ≤ (j : ℝ) := by exact_mod_cast hj1
    have h4 : (j : ℝ) < 4*s := by exact_mod_cast hj4
    have hn : 0 < 20*(s : ℝ)-5*j := by linarith
    exact ⟨div_lt_div_of_pos_left hn (by linarith) (by linarith),
      div_lt_div_of_pos_left hn (by positivity) (by linarith)⟩
  have lo := Finset.sum_lt_sum_of_nonempty ne fun j hj => (point j hj).1
  have hi := Finset.sum_lt_sum_of_nonempty ne fun j hj => (point j hj).2
  rw [← Finset.sum_div, pulse_sum s pos] at lo hi
  rw [show 10*(s : ℝ)*(4*s-1)/(20*s) = (4*s-1)/2 by field_simp; ring] at lo
  rw [show 10*(s : ℝ)*(4*s-1)/(16*s) = 5*(4*s-1)/8 by field_simp; ring] at hi
  unfold pulseTime
  constructor <;> linarith

theorem pulseESS (s : ℕ) (pos : 1 ≤ s) :
    4 < 20*(s : ℝ)/pulseTime s ∧ 20*(s : ℝ)/pulseTime s < 5 := by
  obtain ⟨lo,hi⟩ := pulseBounds s pos
  have hp : 0 < pulseTime s := lt_trans (by positivity) lo
  exact ⟨(lt_div_iff₀ hp).mpr (by linarith), (div_lt_iff₀ hp).mpr (by linarith)⟩

end Decoding

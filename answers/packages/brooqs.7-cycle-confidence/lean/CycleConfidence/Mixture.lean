module

public import CycleConfidence.Defs

public section

open scoped BigOperators
open MeasureTheory

namespace CycleConfidence

private noncomputable def binomialPrefix (n a : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (a + 1), (n.choose j : ℝ)

private theorem binomialPrefix_succ_cut (n a : ℕ) :
    binomialPrefix n (a + 1) = binomialPrefix n a + n.choose (a + 1) := by
  unfold binomialPrefix
  exact Finset.sum_range_succ ..

private theorem binomialPrefix_succ_top (n a : ℕ) :
    binomialPrefix (n + 1) a = 2 * binomialPrefix n a - n.choose a := by
  induction a with
  | zero => norm_num [binomialPrefix]
  | succ a ih =>
    rw [binomialPrefix_succ_cut, binomialPrefix_succ_cut n a, ih, Nat.choose_succ_succ']
    push_cast
    ring

private theorem mixture_recurrence (a b : ℕ) :
    evidence (a + 1) b + evidence a (b + 1) = 2 * evidence a b := by
  let n := a + b + 1
  have hn : a + 1 ≤ n := by dsimp [n]; omega
  have hca : (0 : ℝ) < n.choose a := by
    exact_mod_cast Nat.choose_pos (show a ≤ n by omega)
  have hca' : (0 : ℝ) < n.choose (a + 1) := by exact_mod_cast Nat.choose_pos hn
  have hbc : (0 : ℝ) < b + 1 := by positivity
  have hnc : (0 : ℝ) < n + 1 := by positivity
  have hchoose :
      (n.choose (a + 1) : ℝ) * (a + 1) = (n.choose a : ℝ) * (b + 1) := by
    have h := Nat.choose_succ_right_eq n a
    have hdiff : n - a = b + 1 := by dsimp [n]; omega
    rw [hdiff] at h
    exact_mod_cast h
  have hden :
      ((n : ℕ) : ℝ) * ((a + b).choose a : ℝ) = (n.choose a : ℝ) * (b + 1) := by
    have h := Nat.choose_mul_succ_eq (a + b) a
    have hdiff : a + b + 1 - a = b + 1 := by omega
    rw [hdiff] at h
    change (a + b).choose a * n = n.choose a * (b + 1) at h
    rw [mul_comm _ n] at h
    exact_mod_cast h
  have hleft : evidence (a + 1) b =
      ((a + 1 : ℝ) * binomialPrefix (n + 1) (a + 1)) /
        ((n + 1 : ℝ) * (n.choose a : ℝ) * (b + 1)) := by
    unfold evidence
    rw [show a + 1 + b = n by dsimp [n]; omega]
    change binomialPrefix (n + 1) (a + 1) / (((n + 1 : ℕ) : ℝ) * n.choose (a + 1)) = _
    push_cast
    apply (div_eq_div_iff (mul_ne_zero hnc.ne' hca'.ne')
      (mul_ne_zero (mul_ne_zero hnc.ne' hca.ne') hbc.ne')).mpr
    linear_combination -(n + 1 : ℝ) * binomialPrefix (n + 1) (a + 1) * hchoose
  have hright : evidence a (b + 1) =
      ((b + 1 : ℝ) * binomialPrefix (n + 1) a) /
        ((n + 1 : ℝ) * (n.choose a : ℝ) * (b + 1)) := by
    unfold evidence
    rw [show a + (b + 1) = n by dsimp [n]; omega]
    change binomialPrefix (n + 1) a / (((n + 1 : ℕ) : ℝ) * n.choose a) = _
    push_cast
    apply (div_eq_div_iff (mul_ne_zero hnc.ne' hca.ne')
      (mul_ne_zero (mul_ne_zero hnc.ne' hca.ne') hbc.ne')).mpr
    ring
  have hp : evidence a b = binomialPrefix n a / ((n.choose a : ℝ) * (b + 1)) := by
    change binomialPrefix n a / ((n : ℝ) * ((a + b).choose a : ℝ)) = _
    rw [hden]
  have hsum : (a + 1 : ℝ) * binomialPrefix (n + 1) (a + 1) +
      (b + 1 : ℝ) * binomialPrefix (n + 1) a =
        (n + 1 : ℝ) * (2 * binomialPrefix n a) := by
    rw [binomialPrefix_succ_cut (n + 1) a, binomialPrefix_succ_top n a, Nat.choose_succ_succ']
    push_cast
    have hc : (n : ℝ) = a + b + 1 := by dsimp [n]; push_cast; ring
    rw [hc]
    linear_combination hchoose
  rw [hleft, hright, hp, ← add_div, hsum]
  field_simp

private noncomputable def mixture (a b : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (1 + t)^a * (1 - t)^b

private theorem mixture_add (a b : ℕ) :
    mixture (a + 1) b + mixture a (b + 1) = 2 * mixture a b := by
  have cont (a' b' : ℕ) : Continuous (fun t : ℝ => (1 + t)^a' * (1 - t)^b') := by
    fun_prop
  unfold mixture
  rw [← intervalIntegral.integral_add ((cont (a + 1) b).intervalIntegrable 0 1)
    ((cont a (b + 1)).intervalIntegrable 0 1), ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [pow_succ]
  ring

theorem integral_evidence (a b : ℕ) :
    (∫ t in (0:ℝ)..1, (1+t)^a * (1-t)^b) = evidence a b := by
  change mixture a b = evidence a b
  induction a generalizing b with
  | zero =>
    have change_variable := intervalIntegral.integral_comp_sub_left
      (f := fun x : ℝ => x^b) (a := 0) (b := 1) 1
    unfold mixture evidence
    simp only [pow_zero, one_mul, zero_add, Finset.sum_range_one, Nat.choose_zero_right,
      Nat.cast_one, mul_one]
    rw [change_variable]
    norm_num [integral_pow, Nat.cast_succ]
  | succ a ih =>
    have hm := mixture_add a b
    have he := mixture_recurrence a b
    rw [ih b, ih (b + 1)] at hm
    linarith

theorem expected_evidence_step_le (a b : ℕ) (pWin pLoss : ℝ) (hnull : pWin ≤ pLoss) :
    pWin * evidence (a + 1) b + pLoss * evidence a (b + 1) +
      (1 - pWin - pLoss) * evidence a b ≤ evidence a b := by
  have cont (a' b' : ℕ) : Continuous (fun t : ℝ => (1 + t)^a' * (1 - t)^b') := by
    fun_prop
  have hordered : evidence a (b + 1) ≤ evidence (a + 1) b := by
    rw [← integral_evidence a (b + 1), ← integral_evidence (a + 1) b]
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((cont a (b + 1)).intervalIntegrable 0 1) ((cont (a + 1) b).intervalIntegrable 0 1)
    intro t ht
    obtain ⟨ht₀, ht₁⟩ := ht
    simp only [pow_succ]
    have hmul : 0 ≤ (1 + t)^a * (1 - t)^b :=
      mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
    have hscaled := mul_le_mul_of_nonneg_left (show 1 - t ≤ 1 + t by linarith) hmul
    linear_combination hscaled
  have hmean := mixture_recurrence a b
  have hsign := mul_nonneg (sub_nonneg.mpr hnull) (sub_nonneg.mpr hordered)
  nlinarith only [hmean, hsign, congrArg (· * (pWin + pLoss)) hmean]

end CycleConfidence

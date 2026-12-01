module
public import BalancedMoments.Fibres

namespace BalancedMoments
@[expose] public noncomputable section

theorem log_two_bounds : (2 : ℝ) / 3 < logTwo ∧ logTwo < 1 := by
  constructor
  · have h := Real.lt_log_one_add_of_pos (x := (1 : ℝ)) (by norm_num)
    norm_num [logTwo] at h ⊢
    exact h
  · have h := Real.log_lt_sub_one_of_pos (x := (2 : ℝ)) (by norm_num) (by norm_num)
    norm_num [logTwo] at h ⊢
    exact h

theorem h_bounds : (1 : ℝ) / 6 < shortH ∧ (7 : ℝ) / 12 < longH ∧
    longH = 2 * shortH + 1 / 4 := by
  have h := log_two_bounds.1
  dsimp [shortH, longH]
  constructor
  · linarith
  constructor
  · linarith
  ring

theorem log_half : Real.log ((1 : ℝ) / 2) = -logTwo := by
  simpa [logTwo, one_div] using Real.log_inv (2 : ℝ)

theorem log_quarter : Real.log ((1 : ℝ) / 4) = -2 * logTwo := by
  have hp := Real.log_pow (2 : ℝ) 2
  norm_num at hp
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, hp]
  dsimp [logTwo]
  ring

theorem base_valid {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Valid (base a b) := by
  dsimp [Valid, base]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, ha, hb,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem swap_left_change (a : ℝ) :
    2 * logTwo * swappedA a - logTwo * a =
      -logTwo * (a + 2) / (4 * longH) := by
  have hh : longH ≠ 0 := ne_of_gt (lt_trans (by norm_num) h_bounds.2.1)
  dsimp [swappedA]
  field_simp [hh]
  rw [h_bounds.2.2]
  ring

theorem swap_right_change (b : ℝ) :
    logTwo * swappedB b - 2 * logTwo * b =
      logTwo * (b + 1) / (4 * shortH) := by
  have hh : shortH ≠ 0 := ne_of_gt (lt_trans (by norm_num) h_bounds.1)
  dsimp [swappedB]
  field_simp [hh]
  rw [h_bounds.2.2]
  ring

theorem swapped_valid {a b : ℝ} (ha : 10 ≤ a) (ha1 : a ≤ 11)
    (hb : 10 ≤ b) (hb1 : b ≤ 11) : Valid (swapped a b) := by
  have hL := log_two_bounds
  have hA := h_bounds.1
  have hB := h_bounds.2.1
  have hLp : 0 < logTwo := by linarith
  have hAp : 0 < shortH := by linarith
  have hBp : 0 < longH := by linarith
  have hrateA : 0 < swappedA a := by
    apply div_pos _ hBp
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (le_of_lt hAp)]
  have hrateB : 0 < swappedB b := by
    apply div_pos _ hAp
    nlinarith [mul_pos (by linarith : 0 < b) hBp]
  have hla : 0 < 30 + logTwo * a - 2 * logTwo * swappedA a := by
    have hi := swap_left_change a
    have hv : 0 < logTwo * (a + 2) / (4 * longH) := by positivity
    have hi' : 2 * logTwo * swappedA a - logTwo * a =
        -(logTwo * (a + 2) / (4 * longH)) := by
      rw [hi]
      ring
    linarith only [hi', hv]
  have hterm : logTwo * (b + 1) / (4 * shortH) < 30 := by
    apply (div_lt_iff₀ (by positivity : 0 < 4 * shortH)).2
    have ht := mul_lt_mul_of_pos_right hL.2 (by linarith : 0 < b + 1)
    nlinarith
  have hlc : 0 < 30 + 2 * logTwo * b - logTwo * swappedB b := by
    have hi := swap_right_change b
    linarith
  exact ⟨by norm_num [swapped], by norm_num [swapped], by norm_num [swapped],
    by norm_num [swapped], hrateA, hrateB, by norm_num [swapped], hla, hla, hlc, hlc⟩

theorem swapped_is_reconstruction (a b : ℝ) :
    swapped a b = reconstruct (base a b) (1 / 4) := by
  have hA : shortH ≠ 0 := ne_of_gt (lt_trans (by norm_num) h_bounds.1)
  have hB : longH ≠ 0 := ne_of_gt (lt_trans (by norm_num) h_bounds.2.1)
  have hhalf : H ((1 : ℝ) / 2) = shortH := by rw [H, log_half]; dsimp [shortH]; ring
  have hquarter : H ((1 : ℝ) / 4) = longH := by rw [H, log_quarter]; dsimp [longH]; ring
  have hra : rateA (base a b) (1 / 4) = swappedA a := by
    unfold rateA deltaA denominator survival
    norm_num [base, hhalf, hquarter]
    dsimp [swappedA]
    field_simp [hB]
    ring
  have hrb : rateB (base a b) (1 / 4) = swappedB b := by
    unfold rateB deltaC denominator survival
    norm_num [base, hhalf, hquarter]
    dsimp [swappedB]
    field_simp [hA]
    ring
  apply Parameters.ext <;>
    simp only [swapped, reconstruct, hra, hrb, nonmatchA, nonmatchB, nonmatchC,
      nonmatchD, leftLength, rightLength, log_half, log_quarter] <;>
      norm_num [base, survival, log_half, log_quarter] <;> ring

theorem swapped_same_means {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    means (swapped a b) = means (base a b) := by
  rw [swapped_is_reconstruction]
  exact reconstruct_means (base_valid ha hb) (by norm_num [survival, base]) (by norm_num)

theorem explicit_internal_gap :
    internalLength (base 10 10) < internalLength (swapped 10 10) := by
  have hL : 0 < logTwo := by have := log_two_bounds.1; linarith
  have hA : 0 < shortH := by have := h_bounds.1; linarith
  have hB : 0 < longH := by have := h_bounds.2.1; linarith
  have hchange : internalLength (swapped 10 10) - internalLength (base 10 10) =
      logTwo * (11 * longH - 12 * shortH) / (4 * shortH * longH) := by
    dsimp [internalLength, leftLength, rightLength, base, swapped]
    rw [log_half, log_quarter]
    have h1 := swap_left_change 10
    have h2 := swap_right_change 10
    calc
      -(-2 * logTwo) * swappedA 10 + -(-logTwo) * swappedB 10 -
          (-(-logTwo) * 10 + -(-2 * logTwo) * 10) =
          (2 * logTwo * swappedA 10 - logTwo * 10) +
          (logTwo * swappedB 10 - 2 * logTwo * 10) := by ring
      _ = -logTwo * (10 + 2) / (4 * longH) + logTwo * (10 + 1) / (4 * shortH) := by rw [h1, h2]
      _ = _ := by field_simp [ne_of_gt hA, ne_of_gt hB]; ring
  have hnum : 0 < 11 * longH - 12 * shortH := by rw [h_bounds.2.2]; linarith
  have hg : 0 < logTwo * (11 * longH - 12 * shortH) / (4 * shortH * longH) := by positivity
  linarith

theorem positive_length_counterexample :
    Valid (base 10 10) ∧ Valid (swapped 10 10) ∧
    means (base 10 10) = means (swapped 10 10) ∧
    internalLength (base 10 10) < internalLength (swapped 10 10) := by
  exact ⟨base_valid (by norm_num) (by norm_num),
    swapped_valid (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    (swapped_same_means (by norm_num) (by norm_num)).symm, explicit_internal_gap⟩

theorem linear_decomposition (w : Weights) (p : Parameters) :
    linearLength w p =
      w.wa * (nonmatchA p - 2 * p.c / 3) +
      w.wb * (nonmatchB p - 2 * p.c / 3) +
      w.wc * (nonmatchC p - 2 * p.c / 3) +
      w.wd * (nonmatchD p - 2 * p.c / 3) +
      (w.wi - w.wa - w.wb) * leftLength p +
      (w.wi - w.wc - w.wd) * rightLength p := by
  dsimp [linearLength, nonmatchA, nonmatchB, nonmatchC, nonmatchD, internalLength]
  ring

theorem linear_gap (w : Weights) (a b : ℝ) :
    linearLength w (swapped a b) - linearLength w (base a b) =
      (w.wi - w.wa - w.wb) * (-logTwo * (a + 2) / (4 * longH)) +
      (w.wi - w.wc - w.wd) * (logTwo * (b + 1) / (4 * shortH)) := by
  have h1 := swap_left_change a
  have h2 := swap_right_change b
  dsimp [linearLength, internalLength, leftLength, rightLength, swapped, base]
  rw [log_half, log_quarter]
  calc
    _ = (w.wi - w.wa - w.wb) * (2 * logTwo * swappedA a - logTwo * a) +
        (w.wi - w.wc - w.wd) * (logTwo * swappedB b - 2 * logTwo * b) := by ring
    _ = _ := by rw [h1, h2]

theorem moment_determined_iff (w : Weights) :
    MomentDetermined w ↔ w.wi = w.wa + w.wb ∧ w.wi = w.wc + w.wd := by
  constructor
  · intro h
    have hz (a b : ℝ) (ha : 10 ≤ a) (ha1 : a ≤ 11) (hb : 10 ≤ b) (hb1 : b ≤ 11) :
        (w.wi - w.wa - w.wb) * (-logTwo * (a + 2) / (4 * longH)) +
        (w.wi - w.wc - w.wd) * (logTwo * (b + 1) / (4 * shortH)) = 0 := by
      have he := h (base a b) (swapped a b)
        (base_valid (by linarith) (by linarith)) (swapped_valid ha ha1 hb hb1)
        (swapped_same_means (by linarith) (by linarith)).symm
      have hg := linear_gap w a b
      linarith
    have h00 := hz 10 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h10 := hz 11 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h01 := hz 10 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hA : shortH ≠ 0 := ne_of_gt (lt_trans (by norm_num) h_bounds.1)
    have hB : longH ≠ 0 := ne_of_gt (lt_trans (by norm_num) h_bounds.2.1)
    have hL : logTwo ≠ 0 := ne_of_gt (lt_trans (by norm_num) log_two_bounds.1)
    have hα : logTwo * (w.wi - w.wa - w.wb) / (4 * longH) = 0 := by
      linear_combination h00 - h10
    have hβ : logTwo * (w.wi - w.wc - w.wd) / (4 * shortH) = 0 := by
      linear_combination h01 - h00
    have hnα : logTwo * (w.wi - w.wa - w.wb) = 0 := by
      have := (div_eq_iff (mul_ne_zero (by norm_num) hB)).1 hα
      simpa using this
    have hnβ : logTwo * (w.wi - w.wc - w.wd) = 0 := by
      have := (div_eq_iff (mul_ne_zero (by norm_num) hA)).1 hβ
      simpa using this
    have ha0 := (mul_eq_zero.mp hnα).resolve_left hL
    have hb0 := (mul_eq_zero.mp hnβ).resolve_left hL
    constructor <;> linarith
  · rintro ⟨ha, hb⟩ p r hp hr hm
    rcases (same_means_iff hp hr).1 hm with ⟨hc, _, _, _, hna, hnb, hnc, hnd⟩
    rw [linear_decomposition, linear_decomposition]
    have ha0 : w.wi - w.wa - w.wb = 0 := by linarith
    have hb0 : w.wi - w.wc - w.wd = 0 := by linarith
    simp only [ha0, hb0, zero_mul, add_zero, hc, hna, hnb, hnc, hnd]

theorem cross_cherry_path (p : Parameters) :
    p.la + internalLength p + p.lc = nonmatchA p + nonmatchC p - 4 * p.c / 3 := by
  dsimp [internalLength, nonmatchA, nonmatchC]
  ring

theorem cross_cherry_basis (w : Weights) (p : Parameters)
    (ha : w.wi = w.wa + w.wb) (hc : w.wi = w.wc + w.wd) :
    linearLength w p =
      (w.wa - w.wd) * (p.la + internalLength p + p.lc) +
      w.wd * (p.la + internalLength p + p.ld) +
      w.wb * (p.lb + internalLength p + p.lc) := by
  have hc' : w.wc = w.wa + w.wb - w.wd := by linarith
  dsimp [linearLength]
  rw [ha, hc']
  ring

theorem no_internal_inverse :
    ¬ ∃ f : Means → ℝ, ∀ p : Parameters, Valid p → f (means p) = internalLength p := by
  rintro ⟨f, hf⟩
  rcases positive_length_counterexample with ⟨hp, hr, hm, hlt⟩
  have he : internalLength (base 10 10) = internalLength (swapped 10 10) := by
    rw [← hf _ hp, ← hf _ hr, hm]
  exact (ne_of_lt hlt) he

end
end BalancedMoments

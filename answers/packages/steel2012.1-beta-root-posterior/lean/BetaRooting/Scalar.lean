import BetaRooting.Defs

namespace BetaRooting

lemma step_den_pos {b x : ℝ} (hb : 0 < b) (hx : 0 < x) (k : ℕ) :
    0 < 2 * b + k + x := by positivity

lemma psiIndex_pos {b : ℝ} (hb : 0 < b) (k : ℕ) : 0 < psiIndex b k := by
  induction k with
  | zero => simpa [psiIndex] using hb
  | succ k ih =>
      simp only [psiIndex]
      exact div_pos (mul_pos (by positivity) ih) (step_den_pos hb ih k)

lemma psi_pos {b : ℝ} (hb : 0 < b) (n : ℕ) : 0 < psi b n := by
  unfold psi
  split_ifs
  · norm_num
  · exact psiIndex_pos hb _

/-- The invariant separating the central and peripheral regimes. -/
theorem threshold_identity {b x : ℝ} (hb : 0 < b) (hx : 0 < x) (k : ℕ) :
    step b k x - (1 - b) =
      (2 * b + k) * (x - (1 - b)) / (2 * b + k + x) := by
  have hd : 2 * b + k + x ≠ 0 := ne_of_gt (step_den_pos hb hx k)
  unfold step
  field_simp [hd]
  ring

theorem increment_identity {b x : ℝ} (hb : 0 < b) (hx : 0 < x) (k : ℕ) :
    step b k x - x = x * (1 - b - x) / (2 * b + k + x) := by
  have hd : 2 * b + k + x ≠ 0 := ne_of_gt (step_den_pos hb hx k)
  unfold step
  field_simp [hd]
  ring

lemma above_threshold {b : ℝ} (hb : (1 : ℝ) / 2 < b) (k : ℕ) :
    1 - b < psiIndex b k := by
  have bp : 0 < b := by linarith
  induction k with
  | zero => simp only [psiIndex]; linarith
  | succ k ih =>
      have hi := threshold_identity bp (psiIndex_pos bp k) k
      have hp : 0 < (2 * b + (k : ℝ)) * (psiIndex b k - (1 - b)) /
          (2 * b + k + psiIndex b k) :=
        div_pos (mul_pos (by positivity) (sub_pos.mpr ih)) (step_den_pos bp (psiIndex_pos bp k) k)
      change 1 - b < step b k (psiIndex b k)
      linarith

lemma below_threshold {b : ℝ} (hb : 0 < b) (hh : b < (1 : ℝ) / 2) (k : ℕ) :
    psiIndex b k < 1 - b := by
  induction k with
  | zero => simp only [psiIndex]; linarith
  | succ k ih =>
      have hi := threshold_identity hb (psiIndex_pos hb k) k
      have hn : (2 * b + (k : ℝ)) * (psiIndex b k - (1 - b)) /
          (2 * b + k + psiIndex b k) < 0 :=
        div_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr ih))
          (step_den_pos hb (psiIndex_pos hb k) k)
      change step b k (psiIndex b k) < 1 - b
      linarith

theorem psiIndex_strictAnti {b : ℝ} (hb : (1 : ℝ) / 2 < b) :
    StrictAnti (psiIndex b) := by
  have bp : 0 < b := by linarith
  apply strictAnti_nat_of_succ_lt
  intro k
  have hi := increment_identity bp (psiIndex_pos bp k) k
  have hn : psiIndex b k * (1 - b - psiIndex b k) /
      (2 * b + k + psiIndex b k) < 0 :=
    div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (psiIndex_pos bp k)
        (sub_neg.mpr (above_threshold hb k)))
      (step_den_pos bp (psiIndex_pos bp k) k)
  change step b k (psiIndex b k) < psiIndex b k
  linarith

theorem psiIndex_strictMono {b : ℝ} (hb : 0 < b) (hh : b < (1 : ℝ) / 2) :
    StrictMono (psiIndex b) := by
  apply strictMono_nat_of_lt_succ
  intro k
  have hi := increment_identity hb (psiIndex_pos hb k) k
  have hp : 0 < psiIndex b k * (1 - b - psiIndex b k) /
      (2 * b + k + psiIndex b k) := by
    exact div_pos (mul_pos (psiIndex_pos hb k)
      (sub_pos.mpr (below_threshold hb hh k)))
      (step_den_pos hb (psiIndex_pos hb k) k)
  change psiIndex b k < step b k (psiIndex b k)
  linarith

theorem psiIndex_pda (k : ℕ) : psiIndex (1 / 2) k = 1 / 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [psiIndex, ih]
      have hd : (2 : ℝ) * (1 / 2) + k + 1 / 2 ≠ 0 := by positivity
      field_simp [hd]
      ring

theorem psi_order_central {b : ℝ} (hb : (1 : ℝ) / 2 < b)
    {i j : ℕ} (hi : 2 ≤ i) (hij : i < j) : psi b j < psi b i := by
  have hj : 2 ≤ j := by omega
  simp only [psi, not_lt.mpr hi, not_lt.mpr hj, if_false]
  exact psiIndex_strictAnti hb (by omega)

theorem psi_order_peripheral {b : ℝ} (hb : 0 < b) (hh : b < (1 : ℝ) / 2)
    {i j : ℕ} (hi : 2 ≤ i) (hij : i < j) : psi b i < psi b j := by
  have hj : 2 ≤ j := by omega
  simp only [psi, not_lt.mpr hi, not_lt.mpr hj, if_false]
  exact psiIndex_strictMono hb hh (by omega)

end BetaRooting

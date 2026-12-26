import RadialDistributions.Radial

noncomputable section
open scoped BigOperators

namespace RadialDistributions

theorem pair_count_identity (m : ℕ) :
    2 * ((m + 2).choose 2 : ℝ) = ((m : ℝ) + 2) * ((m : ℝ) + 1) := by
  have hf := Nat.choose_mul_factorial_mul_factorial (n := m + 2) (k := 2) (by omega)
  have hn : (m + 2).choose 2 * 2 * m.factorial =
      (m + 2) * (m + 1) * m.factorial := by
    norm_num [Nat.factorial_succ] at hf
    rw [mul_assoc (m + 2)]
    exact hf
  have he : ((m + 2).choose 2 : ℝ) * 2 * (m.factorial : ℝ) =
      ((m : ℝ) + 2) * ((m : ℝ) + 1) * (m.factorial : ℝ) := by exact_mod_cast hn
  have hp : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  nlinarith

theorem history_factorial_identity (d : ℕ) :
    (historyCount d : ℝ) * (2 : ℝ) ^ (d + 1) =
      ((d + 2).factorial : ℝ) * ((d + 1).factorial : ℝ) := by
  induction d with
  | zero => norm_num [historyCount]
  | succ d ih =>
      have hp := pair_count_identity (d + 1)
      have hp' : 2 * ((d + 3).choose 2 : ℝ) = ((d : ℝ) + 3) * ((d : ℝ) + 2) := by
        norm_num [add_assoc] at hp
        exact hp
      change (((d + 3).choose 2 * historyCount d : ℕ) : ℝ) * (2 : ℝ) ^ (d + 2) =
        ((d + 3).factorial : ℝ) * ((d + 2).factorial : ℝ)
      push_cast
      rw [pow_succ]
      calc
        ((d + 3).choose 2 : ℝ) * (historyCount d : ℝ) * (2 ^ (d + 1) * 2) =
            (2 * ((d + 3).choose 2 : ℝ)) * ((historyCount d : ℝ) * 2 ^ (d + 1)) := by ring
        _ = (((d : ℝ) + 3) * ((d : ℝ) + 2)) *
            (((d + 2).factorial : ℝ) * ((d + 1).factorial : ℝ)) := by rw [hp', ih]
        _ = ((d + 3).factorial : ℝ) * ((d + 2).factorial : ℝ) := by
          rw [Nat.factorial_succ (d + 2), Nat.factorial_succ (d + 1)]
          push_cast
          ring

theorem center_normalizer_ratio (d : ℕ) (hd : 0 < d) (p b : ℝ)
    (hp : 0 < p) (hb : 0 < b) :
    starNormalizer d p b / deepNormalizer d p b =
      ((d + 2).factorial : ℝ) / (2 : ℝ) ^ (d + 1) := by
  have hg : gammaScale d p b ≠ 0 := ne_of_gt (gammaScale_pos d hd p b hp hb)
  have hf : (d.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  have hh := history_factorial_identity d
  rw [Nat.factorial_succ d] at hh
  push_cast at hh
  unfold starNormalizer deepNormalizer
  field_simp [hg, hf, hd1]
  nlinarith [hh]

theorem factorial_exceeds_power (d : ℕ) (hd : 0 < d) :
    (2 : ℕ) ^ (d + 1) < (d + 2).factorial := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  clear hd
  induction k with
  | zero => norm_num
  | succ k ih =>
      change 2 ^ (k + 3) < (k + 4).factorial
      rw [pow_succ, Nat.factorial_succ]
      change 2 ^ (k + 2) < (k + 3).factorial at ih
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 2))
        (by rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega))

theorem center_normalizer_ratio_gt_one (d : ℕ) (hd : 0 < d) (p b : ℝ)
    (hp : 0 < p) (hb : 0 < b) :
    1 < starNormalizer d p b / deepNormalizer d p b := by
  rw [center_normalizer_ratio d hd p b hp hb]
  apply (one_lt_div (by positivity : 0 < (2 : ℝ) ^ (d + 1))).mpr
  exact_mod_cast factorial_exceeds_power d hd

end RadialDistributions

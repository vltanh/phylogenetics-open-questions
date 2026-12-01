import SymmetricTriples.Defs

namespace SymmetricTriples

theorem other_factorization (q a b : ℝ) :
    otherFactor q a b = (1 - a) * (1 + a + (q - 2) * a * b) := by
  unfold otherFactor
  ring

theorem distinct_factorization (a b : ℝ) :
    distinctFactor a b = (1 - a) * (1 + a - 2 * a * b) := by
  unfold distinctFactor
  ring

theorem factor_difference (q a b : ℝ) :
    cherryFactor q a b - otherFactor q a b = q * a * (a - b) := by
  unfold cherryFactor otherFactor
  ring

theorem factors_positive {q a b : ℝ} (hq : 2 ≤ q) (hp : Params a b) :
    0 < sameFactor q a b ∧ 0 < cherryFactor q a b ∧
      0 < otherFactor q a b ∧ 0 < distinctFactor a b := by
  rcases hp with ⟨hb, hba, ha⟩
  have ha0 : 0 ≤ a := le_trans hb hba
  have hq0 : 0 < q := by linarith
  have hq1 : 0 ≤ q - 1 := by linarith
  have hq2 : 0 ≤ q - 2 := by linarith
  have hab : 0 ≤ a * b := mul_nonneg ha0 hb
  have h1 : 0 ≤ (q - 1) * (a ^ 2 + 2 * a * b) :=
    mul_nonneg hq1 (by nlinarith [sq_nonneg a])
  have h2 : 0 ≤ (q - 1) * (q - 2) * a ^ 2 * b := by positivity
  have hs : 0 < sameFactor q a b := by unfold sameFactor; linarith
  have hc : 0 < otherFactor q a b := by
    rw [other_factorization]
    apply mul_pos (by linarith)
    have : 0 ≤ (q - 2) * a * b := by positivity
    linarith
  have hdiff : 0 ≤ q * a * (a - b) := by positivity
  have hb' : 0 < cherryFactor q a b := by
    have := factor_difference q a b
    linarith
  have hab_le : a * b ≤ a := by nlinarith [mul_nonneg ha0 (show 0 ≤ 1 - b by linarith)]
  have hd : 0 < distinctFactor a b := by
    rw [distinct_factorization]
    exact mul_pos (by linarith) (by linarith)
  exact ⟨hs, hb', hc, hd⟩

theorem score_difference_ac (q : ℝ) (w : PatternData ℝ) (a b : ℝ) :
    score q w .ab a b - score q w .ac a b =
      (w.ab - w.ac) * (Real.log (cherryFactor q a b) - Real.log (otherFactor q a b)) := by
  simp only [score, orient]
  ring

theorem score_difference_bc (q : ℝ) (w : PatternData ℝ) (a b : ℝ) :
    score q w .ab a b - score q w .bc a b =
      (w.ab - w.bc) * (Real.log (cherryFactor q a b) - Real.log (otherFactor q a b)) := by
  simp only [score, orient]
  ring

theorem resolved_wrong_loses {q a b : ℝ} {w : PatternData ℝ}
    (hq : 2 ≤ q) (hp : Params a b) (hba : b < a)
    (hac : w.ac < w.ab) (hbc : w.bc < w.ab) :
    score q w .ac a b < score q w .ab a b ∧
      score q w .bc a b < score q w .ab a b := by
  have hpos := factors_positive hq hp
  have hq0 : 0 < q := by linarith
  have ha : 0 < a := lt_of_le_of_lt hp.1 hba
  have hdiff : 0 < q * a * (a - b) := by positivity
  have hCB : otherFactor q a b < cherryFactor q a b := by
    have := factor_difference q a b
    linarith
  have hlog : 0 < Real.log (cherryFactor q a b) - Real.log (otherFactor q a b) :=
    sub_pos.mpr ((Real.log_lt_log_iff hpos.2.2.1 hpos.2.1).2 hCB)
  have hAC := mul_pos (sub_pos.mpr hac) hlog
  have hBC := mul_pos (sub_pos.mpr hbc) hlog
  rw [← score_difference_ac] at hAC
  rw [← score_difference_bc] at hBC
  exact ⟨by linarith, by linarith⟩

theorem star_score (q : ℝ) (w : PatternData ℝ) (c : Cherry) (s : ℝ) :
    score q w c s s = score q w .ab s s := by
  have h : cherryFactor q s s = otherFactor q s s := by
    have := factor_difference q s s
    nlinarith
  cases c <;> simp only [score, orient, h] <;> ring

theorem saturated_score (q : ℝ) (w : PatternData ℝ) (c : Cherry) :
    score q w c 0 0 = 0 := by
  cases c <;> simp [score, orient, sameFactor, cherryFactor, otherFactor, distinctFactor]

theorem log_likelihood {q a b : ℝ} (n : PatternData ℕ) (c : Cherry)
    (hq : 2 ≤ q) (hp : Params a b) :
    Real.log (likelihood q n c a b) = score q (realData n) c a b := by
  have h := factors_positive hq hp
  have hA := ne_of_gt h.1
  have hB := ne_of_gt h.2.1
  have hC := ne_of_gt h.2.2.1
  have hD := ne_of_gt h.2.2.2
  cases c <;>
    simp [likelihood, score, orient, realData, Real.log_mul,
      pow_ne_zero, hA, hB, hC, hD, Real.log_pow, Nat.cast_add]

theorem likelihood_positive {q a b : ℝ} (n : PatternData ℕ) (c : Cherry)
    (hq : 2 ≤ q) (hp : Params a b) : 0 < likelihood q n c a b := by
  obtain ⟨hs, hc, ho, hd⟩ := factors_positive hq hp
  unfold likelihood
  exact mul_pos (mul_pos (mul_pos (pow_pos hs _) (pow_pos hc _)) (pow_pos ho _)) (pow_pos hd _)

theorem boundary_likelihood_zero (q b : ℝ) (n : PatternData ℕ) (c : Cherry)
    (hn : PositivePairCounts n) : likelihood q n c 1 b = 0 := by
  rcases hn with ⟨hab, hac, hbc⟩
  have h₁ : n.ac + n.bc ≠ 0 := by omega
  have h₂ : n.ab + n.bc ≠ 0 := by omega
  have h₃ : n.ac + n.ab ≠ 0 := by omega
  have ho : otherFactor q 1 b = 0 := by simp [other_factorization]
  cases c <;>
    simp only [likelihood, orient, ho, zero_pow h₁, zero_pow h₂, zero_pow h₃, mul_zero, zero_mul]

theorem boundary_wrong_likelihood_zero (q b : ℝ) (n : PatternData ℕ)
    (hn : 0 < n.ab) :
    likelihood q n .ac 1 b = 0 ∧ likelihood q n .bc 1 b = 0 := by
  have h₁ : n.ab + n.bc ≠ 0 := by omega
  have h₂ : n.ac + n.ab ≠ 0 := by omega
  have ho : otherFactor q 1 b = 0 := by simp [other_factorization]
  constructor <;>
    simp only [likelihood, orient, ho, zero_pow h₁, zero_pow h₂, mul_zero, zero_mul]

theorem star_one_likelihood_zero (q : ℝ) (n : PatternData ℕ) (c : Cherry)
    (hn : 0 < n.ab) : likelihood q n c 1 1 = 0 := by
  have hB : cherryFactor q 1 1 = 0 := by unfold cherryFactor; ring
  have hab : n.ab ≠ 0 := Nat.ne_of_gt hn
  cases c with
  | ab => simp [likelihood, orient, hB, hab]
  | ac => exact (boundary_wrong_likelihood_zero q 1 n hn).1
  | bc => exact (boundary_wrong_likelihood_zero q 1 n hn).2

theorem favours_iff_agreement (q : ℝ) (w : PatternData ℝ) :
    FavoursAB q w ↔
      pairAgreement w .ac < pairAgreement w .ab ∧
      pairAgreement w .bc < pairAgreement w .ab ∧
      mass w < q * pairAgreement w .ab := by
  simp [FavoursAB, pairAgreement]

end SymmetricTriples

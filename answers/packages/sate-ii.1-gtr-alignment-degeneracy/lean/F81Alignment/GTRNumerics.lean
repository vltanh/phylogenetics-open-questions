module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace GTRAlignment

/-- The sharp two-state stationary joint-probability bound. -/
def harmonic (a b : ℝ) : ℝ := a * b / (a + b)

theorem harmonic_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ harmonic a b := div_nonneg (mul_nonneg ha hb) (add_nonneg ha hb)

theorem harmonic_comm (a b : ℝ) : harmonic a b = harmonic b a := by
  simp only [harmonic, mul_comm, add_comm]

theorem harmonic_le_left {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    harmonic a b ≤ a := by
  apply (div_le_iff₀ (add_pos ha hb)).2
  nlinarith [sq_nonneg a]

theorem harmonic_le_quarter {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    harmonic a b ≤ (a + b) / 4 := by
  apply (div_le_iff₀ (add_pos ha hb)).2
  nlinarith [sq_nonneg (a - b)]

theorem two_pairs_bound {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hs : a + b + c + d = 1) :
    harmonic a b * harmonic c d ≤ 1 / 64 := by
  have h₁ := harmonic_le_quarter ha hb
  have h₂ := harmonic_le_quarter hc hd
  have h := mul_le_mul h₁ h₂ (harmonic_nonneg hc.le hd.le)
    (by positivity : 0 ≤ (a + b) / 4)
  have hp : (a + b) * (c + d) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (a + b - (c + d))]
  nlinarith

theorem two_pairs_small_bound {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hs : a + b + c + d = 1) (hsmall : a ≤ 1 / 16) :
    harmonic a b * harmonic c d ≤ 15 / 1024 := by
  have h := mul_le_mul (harmonic_le_left ha hb) (harmonic_le_quarter hc hd)
    (harmonic_nonneg hc.le hd.le) ha.le
  have hprod : a * (c + d) ≤ a * (1 - a) := by
    nlinarith [mul_nonneg ha.le hb.le]
  have hmax : a * (1 - a) ≤ 15 / 256 := by
    have h₁ : 0 ≤ 1 / 16 - a := by linarith
    have h₂ : 0 ≤ 15 / 16 - a := by linarith
    nlinarith [mul_nonneg h₁ h₂]
  nlinarith

theorem one_pair_bound {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hs : a + b + c + d = 1) :
    harmonic a b * c * d ≤ 1 / 108 := by
  have hcd : c * d ≤ (c + d) ^ 2 / 4 := by
    nlinarith [sq_nonneg (c - d)]
  have h := mul_le_mul (harmonic_le_quarter ha hb) hcd
    (mul_nonneg hc.le hd.le) (by positivity : 0 ≤ (a + b) / 4)
  have hs₀ : 0 ≤ a + b := by positivity
  have hs₁ : a + b ≤ 1 := by linarith
  have hfactor : 0 ≤ 4 - 3 * (a + b) := by linarith
  have hcubic : (a + b) * (1 - (a + b)) ^ 2 ≤ 4 / 27 := by
    nlinarith [mul_nonneg (sq_nonneg (3 * (a + b) - 1)) hfactor]
  have hrest : c + d = 1 - (a + b) := by linarith
  rw [hrest] at h
  nlinarith

theorem four_singles_bound {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hs : a + b + c + d = 1) : a * b * c * d ≤ 1 / 108 := by
  have hab : a * b ≤ harmonic a b := by
    apply (le_div_iff₀ (add_pos ha hb)).2
    have hs₁ : a + b ≤ 1 := by linarith
    nlinarith [mul_nonneg (mul_nonneg ha.le hb.le) (sub_nonneg.mpr hs₁)]
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hab hc.le) hd.le
  exact h.trans (one_pair_bound ha hb hc hd hs)

theorem threshold_comparisons :
    (1 / 108 : ℝ) < 15 / 1024 ∧
    (13 / 16 : ℝ) * (1 / 64) < 15 / 1024 ∧
    (13 / 14 : ℝ) ^ 2 * (1 / 64) < 15 / 1024 ∧
    (15 / 1024 : ℝ) < 1 / 64 := by norm_num

end GTRAlignment

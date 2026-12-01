import BinaryPhase.Defs

/-! Exact arithmetic form of the threshold; uncompiled source draft. -/
namespace BinaryPhase

theorem goodCap_iff {u : ℝ} :
    GoodCap u ↔ 1 - Real.sqrt (1/2 : ℝ) ≤ u ∧ u ≤ 1/2 := by
  have hs0 := Real.sqrt_nonneg (1/2 : ℝ)
  have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ 1/2 by norm_num)
  have hs1 : Real.sqrt (1/2 : ℝ) < 1 := by nlinarith
  constructor
  · rintro ⟨hu0, huh, hc⟩
    refine ⟨?_, huh⟩
    by_contra h
    have hd : 0 < 1-u-Real.sqrt (1/2 : ℝ) := by linarith
    have ha : 0 < 1-u+Real.sqrt (1/2 : ℝ) := by linarith
    have hp := mul_pos hd ha
    nlinarith
  · rintro ⟨hl, hh⟩
    refine ⟨by linarith, hh, ?_⟩
    have hd : 0 ≤ Real.sqrt (1/2 : ℝ) - (1-u) := by linarith
    have ha : 0 ≤ Real.sqrt (1/2 : ℝ) + (1-u) := by linarith
    have hp := mul_nonneg hd ha
    nlinarith

end BinaryPhase

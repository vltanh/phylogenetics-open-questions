module

public import GDLPooled.ModelDefs

public import GDLPooled.Expectation
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Algebra.Order.Ring.Unbundled.Basic
public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace GDLPooled

open scoped ENNReal

noncomputable section

theorem countMoment_one_le_two (p : DiscreteLaw ℕ) : countMoment p 1 ≤ countMoment p 2 := by
  apply p.expect_mono
  intro n
  simpa only [pow_one, Nat.cast_pow] using
    (Nat.cast_le (α := ℝ≥0∞)).2 (Nat.le_self_pow (by decide : 2 ≠ 0) n)

theorem rootDiscord_identity (root : DiscreteLaw Stem) (w : Stem → ℝ≥0∞) :
    3 * rootDiscord root w + rootMoment root w 1 = rootMoment root w 3 := by
  have h (t : Stem) :
      3 * (w t * (discordCoeff t.size : ℝ≥0∞)) + w t * (t.size : ℝ≥0∞) =
        w t * (t.size : ℝ≥0∞) ^ 3 := by
    have hc := congrArg (fun n : ℕ => (n : ℝ≥0∞)) (discordCoeff_cube t.size)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at hc
    calc
      _ = w t * (3 * (discordCoeff t.size : ℝ≥0∞) + t.size) := by ring1
      _ = _ := by rw [hc]
  simpa only [DiscreteLaw.expect_add, DiscreteLaw.expect_const_mul, rootDiscord,
    rootMoment, pow_one] using root.expect_congr h

theorem rootCherry_identity (root : DiscreteLaw Stem) (w : Stem → ℝ≥0∞) :
    3 * rootCherry root w + 3 * rootMoment root w 2 =
      rootMoment root w 3 + 2 * rootMoment root w 1 := by
  have h (t : Stem) :
      3 * (w t * (cherryCoeff t.size : ℝ≥0∞)) + 3 * (w t * (t.size : ℝ≥0∞) ^ 2) =
        w t * (t.size : ℝ≥0∞) ^ 3 + 2 * (w t * (t.size : ℝ≥0∞)) := by
    have hc := congrArg (fun n : ℕ => (n : ℝ≥0∞)) (cherryCoeff_cube t.size)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at hc
    calc
      _ = w t * (3 * (cherryCoeff t.size : ℝ≥0∞) + 3 * (t.size : ℝ≥0∞) ^ 2) := by ring1
      _ = w t * ((t.size : ℝ≥0∞) ^ 3 + 2 * t.size) := by rw [hc]
      _ = _ := by ring1
  simpa only [DiscreteLaw.expect_add, DiscreteLaw.expect_const_mul, rootCherry,
    rootMoment, pow_one] using root.expect_congr h

theorem rootMoment_one_le_three (root : DiscreteLaw Stem) (w : Stem → ℝ≥0∞) :
    rootMoment root w 1 ≤ rootMoment root w 3 := by
  apply root.expect_mono
  intro t
  apply mul_le_mul_right
  simpa only [pow_one, Nat.cast_pow] using
    (Nat.cast_le (α := ℝ≥0∞)).2 (Nat.le_self_pow (by decide : 3 ≠ 0) t.size)

theorem rootMoment_one_le_two (root : DiscreteLaw Stem) (w : Stem → ℝ≥0∞) :
    rootMoment root w 1 ≤ rootMoment root w 2 := by
  apply root.expect_mono
  intro t
  apply mul_le_mul_right
  simpa only [pow_one, Nat.cast_pow] using
    (Nat.cast_le (α := ℝ≥0∞)).2 (Nat.le_self_pow (by decide : 2 ≠ 0) t.size)

theorem rootMoment_two_le_three (root : DiscreteLaw Stem) (w : Stem → ℝ≥0∞) :
    rootMoment root w 2 ≤ rootMoment root w 3 := by
  apply root.expect_mono
  intro t
  apply mul_le_mul_right
  have h : t.size ^ 2 ≤ t.size ^ 3 := by
    cases t.size with
    | zero => simp
    | succ n => exact Nat.pow_le_pow_right (Nat.succ_pos n) (by decide : 2 ≤ 3)
  simpa only [Nat.cast_pow] using (Nat.cast_le (α := ℝ≥0∞)).2 h

theorem rootDiscord_le_three (root : DiscreteLaw Stem) (w : Stem → ℝ≥0∞) :
    rootDiscord root w ≤ rootMoment root w 3 := by
  apply root.expect_mono
  intro t
  apply mul_le_mul_right
  have h : discordCoeff t.size ≤ t.size ^ 3 := by
    have hc := discordCoeff_cube t.size
    omega
  simpa only [Nat.cast_pow] using (Nat.cast_le (α := ℝ≥0∞)).2 h

theorem rootCherry_le_three (root : DiscreteLaw Stem) (w : Stem → ℝ≥0∞) :
    rootCherry root w ≤ rootMoment root w 3 := by
  apply root.expect_mono
  intro t
  apply mul_le_mul_right
  have h : cherryCoeff t.size ≤ t.size ^ 3 := by
    have hc := discordCoeff_cube t.size
    dsimp [discordCoeff] at hc
    omega
  simpa only [Nat.cast_pow] using (Nat.cast_le (α := ℝ≥0∞)).2 h

theorem rootDiscord_real (root : DiscreteLaw Stem) (w : Stem → ℝ≥0∞)
    (h3 : rootMoment root w 3 ≠ ∞) :
    (rootDiscord root w).toReal =
      ((rootMoment root w 3).toReal - (rootMoment root w 1).toReal) / 3 := by
  have h1 := ne_top_of_le_ne_top h3 (rootMoment_one_le_three root w)
  have hd := ne_top_of_le_ne_top h3 (rootDiscord_le_three root w)
  have h := congrArg ENNReal.toReal (rootDiscord_identity root w)
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) hd) h1] at h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
  linarith

theorem rootCherry_real (root : DiscreteLaw Stem) (w : Stem → ℝ≥0∞)
    (h3 : rootMoment root w 3 ≠ ∞) :
    (rootCherry root w).toReal =
      ((rootMoment root w 3).toReal + 2 * (rootMoment root w 1).toReal -
        3 * (rootMoment root w 2).toReal) / 3 := by
  have h1 := ne_top_of_le_ne_top h3 (rootMoment_one_le_three root w)
  have h2 := ne_top_of_le_ne_top h3 (rootMoment_two_le_three root w)
  have hc := ne_top_of_le_ne_top h3 (rootCherry_le_three root w)
  have h := congrArg ENNReal.toReal (rootCherry_identity root w)
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) hc)
      (ENNReal.mul_ne_top (by simp) h2),
    ENNReal.toReal_add h3 (ENNReal.mul_ne_top (by simp) h1)] at h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
  linarith

/-- The nonnegative dispersion is established from the actual law using two
independent draws and `2xy ≤ x²+y²`, without assuming a moment inequality. -/
theorem countMoment_variance_nonneg (p : DiscreteLaw ℕ) (h2 : countMoment p 2 ≠ ∞) :
    (countMoment p 1).toReal ^ 2 ≤ (countMoment p 2).toReal := by
  have h : 2 * (countMoment p 1 * countMoment p 1) ≤ countMoment p 2 + countMoment p 2 := by
    have hpoint (s : ℕ × ℕ) :
        (2 : ℝ≥0∞) * ((s.1 : ℝ≥0∞) * s.2) ≤ (s.1 : ℝ≥0∞) ^ 2 + (s.2 : ℝ≥0∞) ^ 2 := by
      have hn := two_mul_le_add_sq s.1 s.2
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using
        (Nat.cast_le (α := ℝ≥0∞)).2 hn
    have hh := (DiscreteLaw.independent p p).expect_mono hpoint
    simpa only [DiscreteLaw.independent, DiscreteLaw.expect_bind, DiscreteLaw.expect_map,
      DiscreteLaw.expect_add, DiscreteLaw.expect_const_mul, DiscreteLaw.expect_mul_const,
      DiscreteLaw.expect_const, countMoment, pow_one] using hh
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h2, h2⟩) h
  rw [ENNReal.toReal_add h2 h2] at hr
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hr
  nlinarith

end

end GDLPooled

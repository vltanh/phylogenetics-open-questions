import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Strict overlap penalty for the truncated Poisson approximation. -/
namespace Decisiveness

open Real

noncomputable def logSlope (x : ℝ) : ℝ := -log (1-x) / x

lemma logSlope_pos {x : ℝ} (hx : 0 < x) (hx' : x < 1) : 0 < logSlope x :=
  div_pos (neg_pos.mpr (log_neg (by linarith) (by linarith))) hx

lemma logSlope_strict {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < 1) :
    logSlope x < logSlope y := by
  have h := strictConcaveOn_log_Ioi.secant_strict_mono (a := (1:ℝ))
    (x := 1-y) (y := 1-x) (by norm_num) (by exact sub_pos.mpr hy)
    (by exact sub_pos.mpr (hxy.trans hy)) (by linarith) (by linarith) (by linarith)
  simpa [logSlope, sub_eq_add_neg, neg_div, div_neg] using h

/-- The strict separation needed even when the untruncated pair moment is large. -/
theorem overlap_ratio {u z : ℝ} (hu : 0 < u) (huz : u < z) (hz : z < 1) :
    ((1-u) * (-log (1-u))) / (u * (-log u)) <
      ((1-z) * (-log (1-z))) / (z * (-log z)) := by
  have h1 := logSlope_strict hu huz hz
  have h2 := logSlope_strict (x := 1-z) (y := 1-u) (by linarith) (by linarith) (by linarith)
  have h := div_lt_div_of_pos_right h1 (logSlope_pos (x := 1-u) (by linarith) (by linarith))
  have h' := div_lt_div_of_pos_left (logSlope_pos (hu.trans huz) hz)
    (logSlope_pos (x := 1-z) (by linarith) (by linarith)) h2
  convert h.trans h' using 1 <;> unfold logSlope <;> rw [sub_sub_cancel] <;> simp only [div_eq_mul_inv, mul_inv_rev, inv_inv] <;> ring

/-- With a d-taxon face and k fresh taxa, the typical conditional rate for
an overlapping face exceeds the exponent required by the number of choices. -/
theorem overlap_gap {p : ℝ} (hp : 0 < p) (hp' : p < 1) {d k : ℕ}
    (hk : 0 < k) (hkd : k < d) :
    (k:ℝ) * (1-p^d) * p^k * (-log (1-p^d)) <
      (d:ℝ) * (1-p^k) * p^d * (-log (1-p^k)) := by
  have hz : p^k < 1 := pow_lt_one₀ hp.le hp' (Nat.ne_of_gt hk)
  have hu : p^d < p^k := pow_lt_pow_right_of_lt_one₀ hp hp' hkd
  have hzlog : 0 < -log (p^k) := neg_pos.mpr (log_neg (pow_pos hp _) hz)
  have hulog : 0 < -log (p^d) := neg_pos.mpr (log_neg (pow_pos hp _) (hu.trans hz))
  have g := (div_lt_div_iff₀ (mul_pos (pow_pos hp _) hulog)
    (mul_pos (pow_pos hp _) hzlog)).mp (overlap_ratio (pow_pos hp d) hu hz)
  rw [log_pow, log_pow] at g
  apply (mul_lt_mul_iff_of_pos_right (neg_pos.mpr (log_neg hp hp'))).mp
  convert g using 1 <;> ring

end Decisiveness

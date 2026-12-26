module
public import RandomClippedNJ.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RandomClippedNJ
open Finset Filter
open scoped Classical

theorem clipped_bounds (a : ℝ) (L : ℕ) (m : ℝ) (ha : 0 < a)
    (hL : 1 ≤ L) (hm : 0 ≤ m) :
    0 ≤ clipped a L m ∧ clipped a L m ≤ a * Real.log L := by
  have h : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have lp : 0 < (L : ℝ) := zero_lt_one.trans_le h
  have floorPos : 0 < (L : ℝ) ^ (-a) := Real.rpow_pos_of_pos lp _
  change 0 ≤ -Real.log (max (1 - 2*m) ((L : ℝ)^(-a))) ∧
    -Real.log (max (1 - 2*m) ((L : ℝ)^(-a))) ≤ _
  constructor
  · have top := Real.rpow_le_one_of_one_le_of_nonpos h (neg_nonpos.mpr ha.le)
    exact neg_nonneg.mpr (Real.log_nonpos (le_max_of_le_right floorPos.le)
      (max_le (by linarith) top))
  · have bound := Real.log_le_log floorPos (le_max_right (1 - 2*m) _)
    rw [Real.log_rpow lp] at bound
    linarith

theorem clipped_mono (a : ℝ) (L : ℕ) (m m' : ℝ) (hL : 1 ≤ L) (hh : m ≤ m') :
    clipped a L m ≤ clipped a L m' := by
  have lp : 0 < (L : ℝ) := by exact_mod_cast hL
  unfold clipped
  exact neg_le_neg (Real.log_le_log
    (lt_max_of_lt_right (Real.rpow_pos_of_pos lp _)) (max_le_max (by linarith) le_rfl))

private lemma log_error (x r δ : ℝ) (hr : 0 < r) (hd : 0 < δ) (hs : δ ≤ 1/2)
    (herr : |x - r| ≤ δ * r) :
    0 < x ∧ |Real.log x - Real.log r| ≤ 2 * δ := by
  obtain ⟨below, above⟩ := abs_le.mp herr
  have near : r ≤ 2 * x := by linarith [mul_le_mul_of_nonneg_right hs hr.le]
  have hx : 0 < x := by linarith
  have hdiv (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (h : u ≤ (1 + 2 * δ) * v) :
      Real.log u - Real.log v ≤ 2 * δ := by
    rw [← Real.log_div hu.ne' hv.ne']
    exact (Real.log_le_sub_one_of_pos (div_pos hu hv)).trans
      (by linarith only [(div_le_iff₀ hv).mpr h])
  refine ⟨hx, abs_le.mpr ⟨?_, hdiv _ _ hx hr ?_⟩⟩
  · have b := hdiv r x hr hx (by linarith [mul_le_mul_of_nonneg_left near hd.le])
    linarith
  · linarith [mul_pos hd hr]

theorem clipped_accuracy (a : ℝ) (L : ℕ) (m t δ : ℝ)
    (hL : 1 ≤ L) (hd : 0 < δ) (hs : δ ≤ 1/2)
    (herr : |(1 - 2*m) - Real.exp (-t)| ≤ δ * Real.exp (-t)) :
    |clipped a L m - min t (a * Real.log L)| ≤ 2 * δ := by
  have lp : 0 < (L : ℝ) := by exact_mod_cast hL
  have floorPos := Real.rpow_pos_of_pos lp (-a)
  obtain ⟨hx, hxlog⟩ := log_error _ _ _ (Real.exp_pos _) hd hs herr
  have form : clipped a L m = min (-Real.log (1 - 2*m)) (a * Real.log L) := by
    change -Real.log (max (1 - 2*m) ((L : ℝ)^(-a))) = _
    have floorEq : a * Real.log L = -Real.log ((L : ℝ)^(-a)) := by
      rw [Real.log_rpow lp, neg_mul, neg_neg]
    rw [floorEq]
    rcases le_total (1 - 2*m) ((L : ℝ)^(-a)) with le | le
    · rw [max_eq_right le, min_eq_right (neg_le_neg (Real.log_le_log hx le))]
    · rw [max_eq_left le, min_eq_left (neg_le_neg (Real.log_le_log floorPos le))]
  rw [form]
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [Real.log_exp] at hxlog
    rw [show -Real.log (1 - 2*m) - t = -(Real.log (1 - 2*m) - -t) by ring, abs_neg]
    exact hxlog
  · rw [sub_self, abs_zero]
    positivity

theorem separationAtScale (t v z : ℝ) (L : ℕ) (hL : 1 ≤ L)
    (hv : |v| ≤ z / Real.sqrt L) (ht : t + Real.log (2*z) ≤ Real.log L / 2)
    (hz : 0 < z) :
    |v| ≤ (z * Real.exp (t - Real.log L / 2)) * Real.exp (-t) ∧
      z * Real.exp (t - Real.log L / 2) ≤ 1/2 := by
  have lp : 0 < (L : ℝ) := by exact_mod_cast hL
  constructor
  · rwa [mul_assoc, ← Real.exp_add, show t - Real.log L / 2 + -t =
      -(Real.log L / 2) by ring, Real.exp_neg, ← Real.log_sqrt lp.le,
      Real.exp_log (Real.sqrt_pos.mpr lp), ← div_eq_mul_inv]
  · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm _ 2, ← mul_assoc,
      ← Real.exp_log (show 0 < 2*z by positivity), ← Real.exp_add, Real.exp_le_one_iff]
    linarith

end RandomClippedNJ

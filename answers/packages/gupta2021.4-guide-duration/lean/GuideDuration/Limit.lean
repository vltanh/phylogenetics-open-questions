module

public import GuideDuration.Regret

public noncomputable section

namespace GuideDuration

open Finset Filter Choice
open scoped Topology

private lemma hold_power (w r : ℝ) (pos : 0 < w) (lo : 0 ≤ r) (hi : r ≤ 1) (n : ℕ) :
    Real.exp (-((n : ℝ)*r) * ((1-w)/w)) ≤ (1-r+r*w)^n := by
  rw [show -((n : ℝ)*r) * ((1-w)/w) = n * (-(r * ((1-w)/w))) by ring, Real.exp_natCast_mul]
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have nn := add_nonneg (sub_nonneg.mpr hi) (mul_nonneg lo pos.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) nn)
  field_simp
  nlinarith only [mul_nonneg (mul_nonneg lo (sub_nonneg.mpr hi)) (sq_nonneg (1-w))]

private lemma refresh_limit (a b w : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (hw : 0 < w) (top : w ≤ 1) (r loss : ℕ → ℝ)
    (valid : ∀ n, 0 < n → 0 < r n ∧ r n ≤ 1)
    (bound : ∀ n, 0 < n → a * (1-r n+r n*w)^n ≤ loss n ∧
      loss n ≤ b * (2-r n) / ((n : ℝ)*r n)) :
    Tendsto loss atTop (𝓝 0) ↔ Tendsto (fun n : ℕ => (n : ℝ)*r n) atTop atTop := by
  constructor
  · intro lim
    refine tendsto_atTop.mpr fun K => ?_
    have pos : 0 < a * Real.exp (-K * ((1-w)/w)) := mul_pos ha (Real.exp_pos _)
    filter_upwards [lim.eventually (gt_mem_nhds pos), eventually_gt_atTop 0] with n lt hn
    obtain ⟨lo, hi⟩ := valid n hn
    by_contra! bad
    have step := hold_power w (r n) hw lo.le hi n
    have le := mul_le_mul_of_nonneg_right (neg_le_neg bad.le)
      (div_nonneg (sub_nonneg.mpr top) hw.le)
    exact (not_le.mpr lt) ((mul_le_mul_of_nonneg_left
      ((Real.exp_le_exp.mpr le).trans step) ha.le).trans (bound n hn).1)
  · intro lim
    refine squeeze_zero' ?_ ?_ ((tendsto_const_nhds (x := b*2)).div_atTop lim)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      obtain ⟨lo, hi⟩ := valid n hn
      have nn := add_nonneg (sub_nonneg.mpr hi) (mul_nonneg lo.le hw.le)
      exact le_trans (mul_nonneg ha.le (pow_nonneg nn n)) (bound n hn).1
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have lo := (valid n hn).1
      exact (bound n hn).2.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_self _ lo.le) hb) (by positivity))

/-- A varying refresh rate yields the best fixed risk exactly when the expected
number of refreshes in the retained window diverges. -/
theorem risk_limit_iff (common blocks : ℕ) (hc : 0 < common) (hb : 0 < blocks)
    (p : Law) (hp : IsLaw p) (pos : 0 < p worst) (hw : p worst < p best) (hg : p guide < p best)
    (h : ℕ → ℕ) (r : ℕ → ℚ) (valid : ∀ n, 0 < n → 0 < r n ∧ r n ≤ 1)
    (decode : ∀ n, Decoder (h n) n blocks) (modal : ∀ n, 0 < n → ModalDecoder (decode n)) :
    Tendsto (fun n => (FullRisk common (h n) n blocks p (r n) (decode n) : ℝ))
        atTop (𝓝 (bestRisk common blocks p : ℝ)) ↔
      Tendsto (fun n : ℕ => (n : ℝ) * (r n : ℝ)) atTop atTop := by
  rw [← tendsto_sub_nhds_zero_iff]
  let t := (blocks : ℚ) / ((common + blocks : ℕ) : ℚ)
  have tpos : 0 < t := by unfold t; positivity
  have bnn : 0 ≤ momentBound p := by
    refine le_trans ?_ (le_max_left _ _)
    have := sub_pos.mpr hw
    have := sub_pos.mpr hg
    unfold momentScore
    positivity
  have top : p worst ≤ 1 := hp.2 ▸ single_le_sum (f := p) (fun i _ => hp.1 i) (mem_univ worst)
  refine refresh_limit (t * (p best - p worst) * p worst : ℚ) (t * momentBound p : ℚ)
    (p worst) ?_ ?_ ?_ ?_ (fun n => (r n : ℝ)) _ ?_ ?_
  · exact Rat.cast_pos.mpr (mul_pos (mul_pos tpos (sub_pos.mpr hw)) pos)
  · exact Rat.cast_nonneg.mpr (mul_nonneg tpos.le bnn)
  · exact Rat.cast_pos.mpr pos
  · exact_mod_cast top
  · intro n hn
    exact_mod_cast valid n hn
  · intro n hn
    have rr := valid n hn
    obtain ⟨lb, ub⟩ := regret_bounds common blocks (h n) n hc hn p hp hw hg
      (r n) rr.1 rr.2 (decode n) (modal n hn)
    change t * _ ≤ _ at lb
    change _ ≤ t * _ at ub
    constructor
    · convert (Rat.cast_le (K := ℝ)).mpr lb using 1 <;> push_cast <;> ring
    · convert (Rat.cast_le (K := ℝ)).mpr ub using 1 <;> push_cast <;> ring

end GuideDuration

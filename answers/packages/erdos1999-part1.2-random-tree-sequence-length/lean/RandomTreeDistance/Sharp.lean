module
public import RandomTreeDistance.Weighted
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RandomTreeDistance
open Finset Filter MeasureTheory
open scoped Classical

private lemma sharp_mass (E : WeightedExperiment) (hE : E.thresholdBounds)
    (n k : ℕ) (a b ε : ℝ) (he : 0 ≤ ε)
    (left : ∀ t, 2 * E.diameter n t < a → 1 - ε ≤ E.success n t k)
    (right : ∀ t, b ≤ 2 * E.diameter n t → E.success n t k ≤ ε) :
    E.shortMass n a - ε ≤ E.jointSuccess n k ∧ E.jointSuccess n k ≤ E.shortMass n b + ε := by
  obtain ⟨prob, _, diam, meas, bd, _, _⟩ := hE
  let _ := E.measurableModel n
  have hp : IsProbabilityMeasure (E.law n) := prob n
  let A (x : ℝ) := {t | 2 * E.diameter n t < x}
  have hA (x : ℝ) : MeasurableSet (A x) :=
    measurableSet_lt (measurable_const.mul (diam n)) measurable_const
  have hi (x : ℝ) : Integrable ((A x).indicator (1 : E.Model n → ℝ)) (E.law n) :=
    (integrable_const (1 : ℝ)).indicator (hA x)
  have hs : Integrable (fun t => E.success n t k) (E.law n) := by
    refine (integrable_const (1 : ℝ)).mono' (meas n k).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (bd n t k).1]
    exact (bd n t k).2
  have hc : Integrable (fun _ => ε) (E.law n) := integrable_const _
  constructor
  · have h := integral_mono ((hi a).sub hc) hs (by
      intro t
      change (A a).indicator 1 t - ε ≤ E.success n t k
      by_cases ht : t ∈ A a
      · rw [Set.indicator_of_mem ht]
        exact left t ht
      · rw [Set.indicator_of_notMem ht]
        exact (sub_nonpos.mpr he).trans (bd n t k).1)
    simp only [Pi.sub_apply, integral_sub (hi a) hc, integral_indicator_one (hA a),
      integral_const, probReal_univ, one_smul] at h
    exact h
  · have h := integral_mono hs ((hi b).add hc) (by
      intro t
      change E.success n t k ≤ (A b).indicator 1 t + ε
      by_cases ht : t ∈ A b
      · rw [Set.indicator_of_mem ht]
        exact (bd n t k).2.trans (le_add_of_nonneg_right he)
      · rw [Set.indicator_of_notMem ht, zero_add]
        exact right t (le_of_not_gt ht))
    simp only [Pi.add_apply, integral_add (hi b) hc, integral_indicator_one (hA b),
      integral_const, probReal_univ, one_smul] at h
    exact h

private lemma sharp_failure {n k : ℕ} {a D : ℝ} (hn : 4 ≤ n) (hk : 0 < k) (ha : 0 < a)
    (h : Real.log (Real.log n) + 2 * |Real.log (min 1 a)| + Real.log 6144 + 2 * D ≤
      Real.log k) :
    recoveryFailureBound n k a D ≤ 1 / (n : ℝ) := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have np := zero_lt_one.trans hn'
  have hp := Real.log_pos hn'
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  have ap : 0 < min 1 a := lt_min one_pos ha
  have scale : 6144 * Real.log n ≤ (k : ℝ) * (min 1 a)^2 * Real.exp (-2 * D) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by norm_num) hp.ne', Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul kp.ne' (pow_ne_zero _ ap.ne'), Real.log_pow, Real.log_exp]
    norm_num
    linarith only [h, neg_le_abs (Real.log (min 1 a))]
  unfold recoveryFailureBound
  rw [← Real.exp_log (pow_pos np 2), ← Real.exp_add,
    Real.log_pow, one_div, ← Real.exp_log np, ← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  rw [Real.log_exp]
  norm_num at scale ⊢
  linarith only [scale]

theorem weightedLimit (E : WeightedExperiment) (hE : E.thresholdBounds)
    (k : ℕ → ℕ) (s : ℕ → ℝ) (F : ℝ → ℝ) (c : ℝ) (hk : ∀ n, 0 < k n)
    (hs : Tendsto s atTop atTop)
    (hbuffer : Tendsto (fun n : ℕ =>
      (Real.log (Real.log n) + 2 * |Real.log (min 1 (E.minLength n))|) / s n) atTop (nhds 0))
    (hscale : Tendsto (fun n : ℕ => Real.log (k n) / s n) atTop (nhds c))
    (hF : ContinuousAt F c)
    (hdiam : ∀ d : ℝ, ContinuousAt F d →
      Tendsto (fun n => E.shortMass n (d * s n)) atTop (nhds (F d)))
    (hleft : ∀ η : ℝ, 0 < η → ∃ d ∈ Set.Ioo (c - η) c, ContinuousAt F d)
    (hright : ∀ η : ℝ, 0 < η → ∃ d ∈ Set.Ioo c (c + η), ContinuousAt F d) :
    Tendsto (fun n => E.jointSuccess n (k n)) atTop (nhds (F c)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε / 3 := by positivity
  obtain ⟨η,hη,near⟩ := Metric.continuousAt_iff.mp hF (ε / 3) he
  obtain ⟨l,⟨hl,lc⟩,cl⟩ := hleft η hη
  obtain ⟨u,⟨cu,hu⟩,cr⟩ := hright η hη
  have lnear := near (x := l) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
  have rnear := near (x := u) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
  rw [Real.dist_eq,abs_lt] at lnear rnear
  have lmass := (hdiam l cl).eventually_const_lt
    (show F c - 2 * (ε/3) < F l by linarith)
  have rmass := (hdiam u cr).eventually_lt_const
    (show F u < F c + 2 * (ε/3) by linarith)
  obtain ⟨R,hR⟩ := hE.2.2.2.2.2.1 (ε/3) he
  have left := ((hscale.sub hbuffer).sub
    ((tendsto_const_nhds (x := Real.log 6144)).div_atTop hs)).eventually_const_lt
      (show l < c - 0 - 0 by simpa)
  have right := (hscale.add
    ((tendsto_const_nhds (x := 2*R)).div_atTop hs)).eventually_lt_const
      (show c + 0 < u by simpa)
  have inv := ((tendsto_const_nhds (x := (1:ℝ))).div_atTop
    tendsto_natCast_atTop_atTop).eventually_lt_const he
  filter_upwards [lmass, rmass, left, right, inv, hs.eventually (eventually_gt_atTop 0),
    eventually_ge_atTop 4] with n hlow hhigh hlarge hsmall herr hpos hn
  rw [← sub_div, ← sub_div, lt_div_iff₀ hpos] at hlarge
  rw [← add_div, div_lt_iff₀ hpos] at hsmall
  have lower (t : E.Model n) (ht : 2 * E.diameter n t < l * s n) :
      1 - ε/3 ≤ E.success n t (k n) := by
    have fail := sharp_failure (D := E.diameter n t) hn (hk n) (hE.2.1 n)
      (by linarith only [hlarge,ht])
    exact (sub_le_sub_left (fail.trans herr.le) 1).trans (hE.2.2.2.2.2.2 n t _ hn (hk n))
  have upper' (t : E.Model n) (ht : u * s n ≤ 2 * E.diameter n t) :
      E.success n t (k n) ≤ ε/3 := hR n t _ (hk n) (by linarith only [ht,hsmall])
  obtain ⟨lo,hi⟩ := sharp_mass E hE n (k n) _ _ _ he.le lower upper'
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [lo,hi,hlow,hhigh]

private lemma sharp_buffer (E : WeightedExperiment) (s : ℕ → ℝ) (a : ℝ)
    (ha : 0 < a) (hmin : ∀ n, a ≤ E.minLength n) (hs : Tendsto s atTop atTop)
    (hll : Tendsto (fun n : ℕ => Real.log (Real.log n) / s n) atTop (nhds 0)) :
    Tendsto (fun n : ℕ =>
      (Real.log (Real.log n) + 2 * |Real.log (min 1 (E.minLength n))|) / s n)
        atTop (nhds 0) := by
  have h : Tendsto (fun n : ℕ => 2 * |Real.log (min 1 (E.minLength n))| / s n)
      atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := 2 * |Real.log (min 1 a)|)).div_atTop hs) ?_ ?_
    · filter_upwards [hs.eventually (eventually_gt_atTop 0)] with n hn
      positivity
    · filter_upwards [hs.eventually (eventually_gt_atTop 0)] with n hn
      apply div_le_div_of_nonneg_right _ hn.le
      have ap : 0 < min 1 a := lt_min one_pos ha
      have mp := le_min (min_le_left (1:ℝ) a) ((min_le_right 1 a).trans (hmin n))
      have mlog := Real.log_nonpos (ap.le.trans mp) (min_le_left _ _)
      rw [abs_of_nonpos mlog]
      linarith only [Real.log_le_log ap mp, neg_le_abs (Real.log (min 1 a))]
  simpa only [add_div,add_zero] using hll.add h

theorem uniformSharpCurve (E : WeightedExperiment) (hE : E.thresholdBounds)
    (k : ℕ → ℕ) (F : ℝ → ℝ) (c μ a : ℝ) (hk : ∀ n, 0 < k n)
    (hμ : 0 < μ) (ha : 0 < a) (hmin : ∀ n, a ≤ E.minLength n)
    (hc : Tendsto (fun n : ℕ => Real.log (k n) / Real.sqrt n) atTop (nhds c))
    (hF : Continuous F)
    (hdiam : ∀ d : ℝ, Tendsto (fun n => E.shortMass n (d * Real.sqrt n)) atTop
      (nhds (F (d / (4 * Real.sqrt 2 * μ))))) :
    Tendsto (fun n => E.jointSuccess n (k n)) atTop
      (nhds (F (c / (4 * Real.sqrt 2 * μ)))) := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have small : Tendsto (fun n : ℕ => Real.log n / Real.sqrt n) atTop (nhds 0) := by
    simpa only [Function.comp_def,Real.sqrt_eq_rpow] using
      ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop)
  have buf := sharp_buffer E _ a ha hmin hs (by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small ?_ ?_
    · filter_upwards [hlog.eventually (eventually_ge_atTop 1)] with n hn
      exact div_nonneg (Real.log_nonneg hn) (Real.sqrt_nonneg _)
    · filter_upwards [hlog.eventually (eventually_ge_atTop 0)] with n hn
      exact div_le_div_of_nonneg_right (Real.log_le_self hn) (Real.sqrt_nonneg _))
  let G := fun d => F (d / (4 * Real.sqrt 2 * μ))
  have hG : Continuous G :=
    hF.comp (continuous_id.div continuous_const (fun _ => by positivity))
  refine weightedLimit E hE k _ G c hk hs buf hc hG.continuousAt
    (fun d _ => hdiam d) ?_ ?_
  · exact fun η hη => ⟨c-η/2,⟨by linarith,by linarith⟩,hG.continuousAt⟩
  · exact fun η hη => ⟨c+η/2,⟨by linarith,by linarith⟩,hG.continuousAt⟩

theorem yuleSharpExponent (E : WeightedExperiment) (hE : E.thresholdBounds)
    (k : ℕ → ℕ) (c v a : ℝ) (hk : ∀ n, 0 < k n) (hv : 0 < v)
    (ha : 0 < a) (hmin : ∀ n, a ≤ E.minLength n)
    (hc : Tendsto (fun n : ℕ => Real.log (k n) / Real.log n) atTop (nhds c))
    (hdiam : ∀ d : ℝ, d ≠ 4 * v →
      Tendsto (fun n => E.shortMass n (d * Real.log n)) atTop
        (nhds (if d < 4 * v then 0 else 1))) :
    (c < 4 * v → Tendsto (fun n => E.jointSuccess n (k n)) atTop (nhds 0)) ∧
    (4 * v < c → Tendsto (fun n => E.jointSuccess n (k n)) atTop (nhds 1)) := by
  have hs : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have buf := sharp_buffer E _ a ha hmin hs
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hs)
  let F : ℝ → ℝ := fun d => if d < 4*v then 0 else 1
  have regular (d : ℝ) (ne : d ≠ 4*v) : ContinuousAt F d := by
    rcases lt_or_gt_of_ne ne with h | h
    · refine (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds h] with x hx
      exact ite_eq_left hx
    · refine (continuousAt_const (y := (1:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds h] with x hx
      exact ite_eq_right (not_lt_of_ge hx.le)
  have jump : ¬ ContinuousAt F (4*v) := by
    intro h
    obtain ⟨δ,hδ,near⟩ := Metric.continuousAt_iff.mp h 1 one_pos
    have below : max 0 (4*v-δ/2) < 4*v := max_lt (by positivity) (by linarith)
    have close := near (x := max 0 (4*v-δ/2)) (by
      rw [Real.dist_eq,abs_lt]
      have lower := le_max_right (0:ℝ) (4*v-δ/2)
      constructor <;> linarith)
    simp [F,below] at close
  have result (ne : c ≠ 4*v) :
      Tendsto (fun n => E.jointSuccess n (k n)) atTop (nhds (F c)) := by
    have hstep (η : ℝ) (hη : 0 < η) :
        ∃ t : ℝ, 0 < t ∧ t < η ∧ t < |c-4*v| := by
      have h := lt_min hη (abs_pos.mpr (sub_ne_zero.mpr ne))
      exact ⟨_,half_pos h,(half_lt_self h).trans_le (min_le_left _ _),
        (half_lt_self h).trans_le (min_le_right _ _)⟩
    refine weightedLimit E hE k _ F c hk hs buf hc (regular c ne)
      (fun d hd => hdiam d (fun eq => jump (eq ▸ hd))) ?_ ?_
    · intro η hη
      obtain ⟨t,ht,small,gap⟩ := hstep η hη
      refine ⟨c-t,⟨by linarith,by linarith⟩,regular _ ?_⟩
      intro eq
      rw [show c-4*v = t by linarith, abs_of_pos ht] at gap
      exact lt_irrefl _ gap
    · intro η hη
      obtain ⟨t,ht,small,gap⟩ := hstep η hη
      refine ⟨c+t,⟨by linarith,by linarith⟩,regular _ ?_⟩
      intro eq
      rw [show c-4*v = -t by linarith, abs_neg, abs_of_pos ht] at gap
      exact lt_irrefl _ gap
  constructor
  · intro h
    simpa only [F,ite_eq_left h] using result h.ne
  · intro h
    simpa only [F,ite_eq_right (not_lt_of_ge h.le)] using result h.ne'

end RandomTreeDistance

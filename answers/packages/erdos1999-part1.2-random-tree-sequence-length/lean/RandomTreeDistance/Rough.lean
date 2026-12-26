module
public import RandomTreeDistance.Pair
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RandomTreeDistance
open Finset Filter
open scoped Classical

private theorem root_top :
    Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

private theorem log_top :
    Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem loglog_top :
    Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
  Real.tendsto_log_atTop.comp log_top

private theorem root_log_top :
    Tendsto (fun n : ℕ => Real.sqrt n / Real.log n) atTop atTop := by
  have h : Tendsto (fun n : ℕ => Real.log n / Real.sqrt n) atTop (nhds 0) := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have h' : Tendsto (fun n : ℕ => Real.log n / Real.sqrt n) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨h, ?_⟩
    filter_upwards [log_top.eventually_gt_atTop 0, root_top.eventually_gt_atTop 0] with n hl hr
    exact div_pos hl hr
  simpa only [Function.comp_def, inv_div] using tendsto_inv_nhdsGT_zero.comp h'

private theorem root_log_ge :
    ∀ᶠ n : ℕ in atTop, Real.log n ≤ Real.sqrt n := by
  filter_upwards [root_log_top.eventually_ge_atTop 1, log_top.eventually_gt_atTop 0] with n h hl
  simpa only [one_mul] using (le_div_iff₀ hl).mp h

private theorem exponent_lower {p : ℝ} (hp : p < 1/2) : 2*p ≤ rateExponent p := by
  unfold rateExponent
  linarith only [Real.log_le_sub_one_of_pos (show 0 < 1-2*p by linarith)]

private theorem exponent_upper {p : ℝ} (hp : 0 < p) (h : p ≤ 1/4) : rateExponent p ≤ 4*p := by
  have hb : 0 < 1-2*p := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hb)
  rw [Real.log_inv] at hlog
  apply hlog.trans
  rw [sub_le_iff_le_add, inv_eq_one_div, div_le_iff₀ hb]
  nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr h)]

private theorem necessary (E : Experiment) (f d z : ℕ → ℝ) (hcor : E.correlationBound f)
    (hz : Tendsto z atTop atTop) (η ε : ℝ) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (gap : η < 1 - 2*ε) (short : ∀ᶠ n in atTop, E.shortMass n (d n) ≤ η)
    (rates : ∀ᶠ n in atTop, 0 < f n ∧ f n < 1/2 ∧ 0 ≤ d n ∧ z n ≤ 2*f n*d n) :
    ∀ᶠ n in atTop, ∀ k : ℕ, 0 < k →
      1 - ε ≤ E.jointSuccess n k → Real.exp (z n) ≤ (k : ℝ) := by
  let H := Real.log (1 + (1 - 2*ε - η)^2)
  have pos : 0 < H := Real.log_pos (lt_add_of_pos_right _ (sq_pos_of_pos (sub_pos.mpr gap)))
  filter_upwards [short, rates, hz.eventually_ge_atTop (-Real.log H)] with n hshort hr hbig
  obtain ⟨hf,hf',hd,hz'⟩ := hr
  intro k hk hconf
  refine le_trans ?_ (joint_sample_lower E f n k hk hf hf' hcor _ η ε hd hη hη' hshort gap hconf)
  change Real.exp (z n) ≤ Real.exp (2 * rateExponent (f n) * d n) * H
  rw [← Real.exp_log pos, ← Real.exp_add, Real.exp_le_exp]
  linarith only [hz',hbig,mul_le_mul_of_nonneg_right (exponent_lower hf') hd]

private theorem fixed_necessary (E : Experiment) (p : ℝ) (hp : 0 < p) (hp' : p < 1/2)
    (cor : E.correlationBound (fun _ => p)) (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (b η ε : ℝ) (hb : 0 < b) (hη : 0 ≤ η) (hη' : η ≤ 1) (gap : η < 1-2*ε)
    (short : ∀ᶠ n in atTop, E.shortMass n (b * L n) ≤ η) :
    ∀ᶠ n in atTop, ∀ k : ℕ, 0 < k → 1 - ε ≤ E.jointSuccess n k →
      Real.exp (2*p*b*L n) ≤ (k : ℝ) := by
  refine necessary E _ _ _ cor (hL.const_mul_atTop (by positivity)) η ε hη hη' gap short ?_
  filter_upwards [hL.eventually_ge_atTop 0] with n hn
  exact ⟨hp,hp',mul_nonneg hb.le hn, (mul_assoc _ _ _).le⟩

private theorem mixed_lower (E : Experiment) (n k : ℕ) (d δ : ℝ) (hδ : 0 ≤ δ)
    (trees : ∀ t, (E.diameter n t : ℝ) < d → 1 - δ ≤ E.success n t k) :
    E.shortMass n d - δ ≤ E.jointSuccess n k := by
  have term (t : Fin (E.modelCount n)) :
      (if (E.diameter n t : ℝ) < d then E.weight n t else 0) - E.weight n t * δ ≤
        E.weight n t * E.success n t k := by
    split
    next ht =>
      simpa only [mul_sub, mul_one] using
        mul_le_mul_of_nonneg_left (trees t ht) (E.weight_nonneg n t)
    next =>
      exact (sub_nonpos.mpr (mul_nonneg (E.weight_nonneg n t) hδ)).trans
        (mul_nonneg (E.weight_nonneg n t) (E.success_bounds n t k).1)
  have h := sum_le_sum (s := univ) fun t _ => term t
  rw [sum_sub_distrib, ← sum_mul, E.weight_sum, one_mul, ← sum_filter] at h
  exact h

private theorem sufficient_log (E : Experiment) (f g : ℕ → ℝ) (hs : E.sufficientBound f g) :
    ∃ a : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ d : ℝ, ∀ k : ℕ,
      0 < f n → f n ≤ g n → g n < 1/2 → 1 - ε/2 ≤ E.shortMass n d →
      Real.exp (a + Real.log (Real.log n) - 2*Real.log (f n) + 2*rateExponent (g n)*d) ≤ k →
      1 - ε ≤ E.jointSuccess n k := by
  obtain ⟨C,hC,sufficient⟩ := hs
  refine ⟨Real.log C, fun ε hε => ?_⟩
  have grow : Tendsto (fun n : ℕ => (n : ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4, log_top.eventually_gt_atTop 0,
    (grow.const_div_atTop C).eventually_le_const (half_pos hε)] with n hn hlog hδ
  intro d k hf hfg hg mass len
  have hb : 0 < 1 - 2*g n := by linarith
  have hr : 0 ≤ rateExponent (g n) := neg_nonneg.mpr (Real.log_nonpos hb.le (by linarith))
  apply le_trans _ (mixed_lower E n k d (C / (n : ℝ)^2) (by positivity) ?_)
  · linarith only [mass,hδ]
  intro t ht
  apply sufficient n t k hn hf hfg hg
  refine le_trans ?_ len
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hC.ne' hlog.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  have h := mul_le_mul_of_nonneg_left ht.le hr
  unfold rateExponent at h ⊢
  linarith only [h]

private theorem fixed_sufficient (E : Experiment) (p q : ℝ) (hp : 0 < p) (hpq : p ≤ q)
    (hq : q < 1/2) (hs : E.sufficientBound (fun _ => p) (fun _ => q))
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop) (large : ∀ᶠ n : ℕ in atTop, Real.log n ≤ L n)
    (B : ℝ) (hB : 0 < B) :
    ∃ A : ℝ, 0 < A ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k : ℕ,
      1 - ε/2 ≤ E.shortMass n (B * L n) → Real.exp (A * L n) ≤ k →
        1 - ε ≤ E.jointSuccess n k := by
  obtain ⟨a,ha⟩ := sufficient_log E _ _ hs
  have hr : 0 ≤ rateExponent q := neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))
  refine ⟨2 + 2*rateExponent q*B, by positivity, fun ε hε => ?_⟩
  filter_upwards [ha ε hε, large, hL.eventually_ge_atTop (a-2*Real.log p),
    log_top.eventually_ge_atTop 0] with n h hl ha' hlog
  intro k mass len
  refine h _ k hp hpq hq mass (le_trans (Real.exp_le_exp.mpr ?_) len)
  linarith only [ha', hl, Real.log_le_self hlog]

private theorem variable_rates :
    ∀ᶠ n : ℕ in atTop, 0 < Real.log n ∧
      1/Real.log n ≤ Real.log (Real.log n)/Real.log n ∧
      Real.log (Real.log n)/Real.log n ≤ 1/4 := by
  have h : Tendsto (fun n : ℕ => Real.log (Real.log n) / Real.log n) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp log_top
  filter_upwards [log_top.eventually_gt_atTop 0, loglog_top.eventually_ge_atTop 1,
    h.eventually_le_const (by norm_num : (0 : ℝ) < 1/4)] with n hl hll hr
  exact ⟨hl,div_le_div_of_nonneg_right hll hl.le,hr⟩

private theorem variable_sufficient (E : Experiment)
    (hs : E.sufficientBound (fun n => 1 / Real.log n)
      (fun n => Real.log (Real.log n) / Real.log n))
    (L : ℕ → ℝ) (large : ∀ᶠ n : ℕ in atTop, Real.log n ≤ L n)
    (B : ℝ) (hB : 0 < B) :
    ∃ A : ℝ, 0 < A ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k : ℕ,
      1 - ε/2 ≤ E.shortMass n (B * L n) →
      Real.exp (A * L n * Real.log (Real.log n) / Real.log n) ≤ k →
        1 - ε ≤ E.jointSuccess n k := by
  obtain ⟨a,ha⟩ := sufficient_log E _ _ hs
  refine ⟨4 + 8*B, by positivity, fun ε hε => ?_⟩
  filter_upwards [ha ε hε, large, loglog_top.eventually_ge_atTop a, variable_rates]
    with n h hl ha' hr
  intro k mass len
  obtain ⟨hlog,hfg,hg⟩ := hr
  have hf : 0 < 1 / Real.log n := by positivity
  have hp := hf.trans_le hfg
  have hL := hlog.trans_le hl
  refine h _ k hf hfg (by linarith only [hg]) mass (le_trans (Real.exp_le_exp.mpr ?_) len)
  rw [one_div, Real.log_inv]
  have h₁ := mul_le_mul_of_nonneg_right (exponent_upper hp hg) (mul_pos hB hL).le
  have h₂ := mul_le_mul_of_nonneg_right hl hp.le
  rw [mul_div_cancel₀ _ hlog.ne'] at h₂
  rw [mul_div_assoc ((4+8*B)*L n)]
  linarith only [ha',h₁,h₂]

private theorem joint_le_one (E : Experiment) (n k : ℕ) : E.jointSuccess n k ≤ 1 := by
  rw [← E.weight_sum n]
  exact sum_le_sum fun t _ => mul_le_of_le_one_right
    (E.weight_nonneg n t) (E.success_bounds n t k).2

private theorem short_nonneg (E : Experiment) (n : ℕ) (d : ℝ) : 0 ≤ E.shortMass n d :=
  sum_nonneg fun t _ => E.weight_nonneg n t

theorem uniform_fixed_confidence (exp : Experiment) (f g ε : ℝ) (hf₀ : 0 < f)
    (hfg : f ≤ g) (hg₁ : g < 1 / 2) (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (hcor : exp.correlationBound (fun _ => f))
    (hsufficient : exp.sufficientBound (fun _ => f) (fun _ => g))
    (hdiam : exp.uniformDiameterFacts) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ (n : ℕ) in atTop, ∀ sites : ℕ, 0 < sites →
      (1 - ε ≤ exp.jointSuccess n sites → Real.exp (c * Real.sqrt n) ≤ (sites : ℝ)) ∧
      (Real.exp (C * Real.sqrt n) ≤ (sites : ℝ) → 1 - ε ≤ exp.jointSuccess n sites) := by
  let η := (1 - 2*ε)/2
  have hη : 0 < η := by unfold η; linarith
  obtain ⟨b,hb,short⟩ := hdiam.2.2 η hη
  obtain ⟨B,hB,large⟩ := hdiam.1 (ε/2) (half_pos hε₀)
  have lower := fixed_necessary exp f hf₀ (hfg.trans_lt hg₁) hcor _ root_top b η ε hb hη.le
    (by unfold η; linarith) (by unfold η; linarith) short
  obtain ⟨A,hA,upper⟩ := fixed_sufficient exp f g hf₀ hfg hg₁ hsufficient
    _ root_top root_log_ge B hB
  refine ⟨2*f*b, A, by positivity, hA, ?_⟩
  filter_upwards [lower, upper ε hε₀, large] with n lo hi mass
  exact fun k hk => ⟨lo k hk, hi k mass⟩

theorem uniform_consistency_iff (exp : Experiment) (f g : ℝ) (hf₀ : 0 < f)
    (hfg : f ≤ g) (hg₁ : g < 1 / 2) (samples : ℕ → ℕ) (hsites : ∀ n, 0 < samples n)
    (hcor : exp.correlationBound (fun _ => f))
    (hsufficient : exp.sufficientBound (fun _ => f) (fun _ => g))
    (hdiam : exp.uniformDiameterFacts) :
    Tendsto (fun n : ℕ => exp.jointSuccess n (samples n)) atTop (nhds 1) ↔
      Tendsto (fun n : ℕ => Real.log (samples n) / Real.sqrt n) atTop atTop := by
  constructor
  · intro h
    apply tendsto_atTop.mpr
    intro M
    let B := (|M|+1) / (2*f)
    have hB : 0 < B := by unfold B; positivity
    obtain ⟨η,hη,short⟩ := hdiam.2.1 B hB
    have small : 0 ≤ 1 - η := by
      obtain ⟨n,h⟩ := short.exists
      exact (short_nonneg _ _ _).trans h
    have necessary' := fixed_necessary exp f hf₀ (hfg.trans_lt hg₁) hcor
      _ root_top B (1-η) (η/4) hB small (by linarith) (by linarith) short
    filter_upwards [necessary', h.eventually_const_le (show 1-η/4 < 1 by linarith),
      root_top.eventually_gt_atTop 0] with n bound high hr
    apply (le_div_iff₀ hr).mpr
    have hm : M ≤ 2*f*B := by
      unfold B
      rw [mul_div_cancel₀ _ (by positivity)]
      linarith only [le_abs_self M]
    refine (mul_le_mul_of_nonneg_right hm hr.le).trans ?_
    apply (Real.le_log_iff_exp_le (by exact_mod_cast hsites n)).mpr
    exact bound _ (hsites n) high
  · intro h
    refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
    · let ε := min ((1-a)/2) (1/4)
      have hε : 0 < ε := lt_min (by linarith) (by norm_num)
      have hε' : ε < 1/2 := (min_le_right _ _).trans_lt (by norm_num)
      obtain ⟨_,A,_,_,upper⟩ :=
        uniform_fixed_confidence exp f g ε hf₀ hfg hg₁ hε hε' hcor hsufficient hdiam
      filter_upwards [upper, h.eventually_ge_atTop A, root_top.eventually_gt_atTop 0]
        with n bound growth hr
      have high := (Real.le_log_iff_exp_le (by exact_mod_cast hsites n)).mp
        ((le_div_iff₀ hr).mp growth)
      apply lt_of_lt_of_le _ ((bound _ (hsites n)).2 high)
      linarith only [ha, show ε ≤ (1-a)/2 from min_le_left _ _]
    · exact Eventually.of_forall fun n => (joint_le_one _ _ _).trans_lt ha

theorem yule_polynomial_bounds (exp : Experiment) (f g : ℝ) (hf₀ : 0 < f)
    (hfg : f ≤ g) (hg₁ : g < 1 / 2)
    (hcor : exp.correlationBound (fun _ => f))
    (hsufficient : exp.sufficientBound (fun _ => f) (fun _ => g))
    (hdiam : exp.yuleDiameterFacts) :
    ∃ a A : ℝ, 0 < a ∧ 0 < A ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ (n : ℕ) in atTop, ∀ sites : ℕ, 0 < sites →
        (sites : ℝ) ≤ Real.exp (a * Real.log n) → exp.jointSuccess n sites ≤ 1 / 2 + ε) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ (n : ℕ) in atTop, ∀ sites : ℕ, 0 < sites →
        Real.exp (A * Real.log n) ≤ (sites : ℝ) → 1 - ε ≤ exp.jointSuccess n sites) := by
  obtain ⟨b,B,hb,hbB,low,high⟩ := hdiam
  obtain ⟨A,hA,upper⟩ := fixed_sufficient exp f g hf₀ hfg hg₁ hsufficient _ log_top
    (Eventually.of_forall fun _ => le_rfl) B (hb.trans hbB)
  refine ⟨f*b, A, by positivity, hA, fun ε hε => ?_, fun ε hε => ?_⟩
  · let η := min ε 1
    have hη : 0 < η := lt_min hε zero_lt_one
    have gap : η < 1 - 2*(1/2-ε) := by
      linarith only [show η ≤ ε from min_le_left _ _, hε]
    have lower := fixed_necessary exp f hf₀ (hfg.trans_lt hg₁) hcor _ log_top
      b η (1/2-ε) hb hη.le (min_le_right _ _) gap (low.eventually_le_const hη)
    filter_upwards [lower, log_top.eventually_gt_atTop 0] with n bound hn
    intro k hk len
    by_contra! hbad
    have hbig := bound k hk (by linarith only [hbad])
    have h := Real.exp_le_exp.mp (hbig.trans len)
    linarith only [h, mul_pos (mul_pos hf₀ hb) hn]
  · filter_upwards [upper ε hε, high.eventually_const_le (show 1-ε/2 < 1 by linarith)]
      with n bound mass
    exact fun k _ => bound k mass

theorem variable_rate_bounds (uniform yule : Experiment) (ε : ℝ)
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (hcor : uniform.correlationBound (fun n => 1 / Real.log n))
    (huniformUpper : uniform.sufficientBound (fun n => 1 / Real.log n)
      (fun n => Real.log (Real.log n) / Real.log n))
    (hyuleUpper : yule.sufficientBound (fun n => 1 / Real.log n)
      (fun n => Real.log (Real.log n) / Real.log n))
    (huniform : uniform.uniformDiameterFacts) (hyule : yule.yuleDiameterFacts) :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ (n : ℕ) in atTop, ∀ sites : ℕ, 0 < sites →
      (1 - ε ≤ uniform.jointSuccess n sites →
        Real.exp (c * Real.sqrt n / Real.log n) ≤ (sites : ℝ)) ∧
      (Real.exp (C * Real.sqrt n * Real.log (Real.log n) / Real.log n) ≤ (sites : ℝ) →
        1 - ε ≤ uniform.jointSuccess n sites)) ∧
    (∃ A : ℝ, 0 < A ∧ ∀ η : ℝ, 0 < η → ∀ᶠ (n : ℕ) in atTop, ∀ sites : ℕ, 0 < sites →
      Real.exp (A * Real.log (Real.log n)) ≤ (sites : ℝ) → 1 - η ≤ yule.jointSuccess n sites) := by
  constructor
  · let η := (1 - 2*ε)/2
    have hη : 0 < η := by unfold η; linarith
    obtain ⟨b,hb,short⟩ := huniform.2.2 η hη
    obtain ⟨B,hB,large⟩ := huniform.1 (ε/2) (half_pos hε₀)
    obtain ⟨A,hA,upper⟩ := variable_sufficient uniform huniformUpper _ root_log_ge B hB
    have lower := necessary uniform _ (fun n => b * Real.sqrt n)
      (fun n => 2*b*(Real.sqrt n/Real.log n)) hcor
      (root_log_top.const_mul_atTop (by positivity)) η ε hη.le
      (by unfold η; linarith) (by unfold η; linarith) short (by
        filter_upwards [variable_rates] with n rates
        obtain ⟨hl,hfg,hg⟩ := rates
        exact ⟨by positivity, by linarith only [hfg,hg], by positivity, le_of_eq (by ring)⟩)
    refine ⟨2*b,A,by positivity,hA,?_⟩
    filter_upwards [lower, upper ε hε₀, large] with n lo hi mass
    intro k hk
    rw [mul_div_assoc (2*b)]
    exact ⟨lo k hk, hi k mass⟩
  · obtain ⟨_,B,hb,hbB,_,high⟩ := hyule
    obtain ⟨A,hA,upper⟩ := variable_sufficient yule hyuleUpper (fun n => Real.log n)
      (Eventually.of_forall fun _ => le_rfl) B (hb.trans hbB)
    refine ⟨A,hA,fun η hη => ?_⟩
    filter_upwards [upper η hη, high.eventually_const_le (show 1-η/2 < 1 by linarith),
      log_top.eventually_gt_atTop 0] with n bound mass hl
    intro k _ len
    apply bound k mass
    rwa [mul_right_comm A, mul_div_cancel_right₀ _ hl.ne']

end RandomTreeDistance

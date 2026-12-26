module

public import ClusterCuts.ER
public import ClusterCuts.TailRatio

@[expose] public noncomputable section

namespace ClusterCuts

open Finset Filter Real
open scoped Topology

private lemma choose_bounds {m k : ℕ} (hk : 0 < k) (h : k + 1 < m) :
    |log ((m-1).choose k) - ((k:ℝ) * log m - log k.factorial)| ≤
      k * ((k:ℝ)+1) / (m-1-k : ℝ) := by
  have sub : k < m-1 := by omega
  have hsub : 0 < m-1 := by omega
  have hm : 1 < m := by omega
  have hm' : (k:ℝ) + 1 < m := by exact_mod_cast h
  have cf : 0 < (m-1).choose k := Nat.choose_pos sub.le
  have fac : 0 < k.factorial := Nat.factorial_pos _
  have mn : 0 < (m:ℝ) - 1 - k := by linarith
  have upper := log_le_log (by positivity) (Nat.choose_le_pow_div (α := ℝ) k (m-1))
  rw [log_div (by positivity) (by positivity),log_pow] at upper
  have mono := log_le_log (by positivity : 0 < ((m-1 : ℕ):ℝ))
    (Nat.cast_le.mpr (Nat.sub_le m 1))
  have pl : (m-1-k)^k ≤ k.factorial * (m-1).choose k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact le_trans (by gcongr; omega) (Nat.pow_sub_le_descFactorial _ _)
  have pc : ((m:ℝ)-1-k)^k ≤ (k.factorial:ℝ) * (m-1).choose k := by
    have g : ((m-1-k:ℕ):ℝ) = (m:ℝ)-1-k := by
      rw [Nat.cast_sub sub.le, Nat.cast_sub hm.le, Nat.cast_one]
    rw [← g]
    exact_mod_cast pl
  have low := log_le_log (by positivity) pc
  rw [log_pow,log_mul (by positivity) (by positivity)] at low
  have d := log_le_sub_one_of_pos (div_pos (by positivity : (0:ℝ) < m) mn)
  rw [log_div (by positivity) mn.ne',
    show (m:ℝ)/(m-1-k)-1 = (k+1)/(m-1-k : ℝ) by field_simp; ring] at d
  rw [abs_le,mul_div_assoc]
  constructor
  · linarith only [low,mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α := ℝ) k)]
  · have pos : 0 ≤ (k:ℝ)*((k+1)/(m-1-k : ℝ)) := by positivity
    linarith only [upper,mul_le_mul_of_nonneg_left mono (Nat.cast_nonneg (α := ℝ) k),pos]

private lemma log_mass_error {m k : ℕ} (hk : 0 < k) (h : k+1 < m)
    (p : ℝ) (hp : 0 < p) (h1 : p < 1) :
    |log (binMass (m-1) p k) - ((k:ℝ) * log (m*p) - log k.factorial - m*p)| ≤
      k * ((k:ℝ)+1) / (m-1-k : ℝ) + (m*p) * p / (1-p) + ((k:ℝ)+1)*p := by
  have hm : 0 < m := by omega
  have hn : k ≤ m-1 := by omega
  have cf := Nat.choose_pos hn
  have hm' : (k:ℝ)+1 < m := by exact_mod_cast h
  have mp := sub_pos.mpr h1
  have mn : 0 < (m:ℝ)-1-k := by linarith
  have lo := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos mp)
    (Nat.cast_nonneg (α := ℝ) m)
  have up := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos mp) mn.le
  have ln := log_nonpos mp.le (by linarith : 1-p ≤ 1)
  have lo' : -(m*p) - (m*p)*p/(1-p) ≤ ((m:ℝ)-1-k)*log (1-p) := by
    rw [show -(m*p) - (m*p)*p/(1-p) = m*(1-(1-p)⁻¹) by field_simp; ring]
    linarith only [lo,ln,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) k) ln]
  unfold binMass
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, Nat.cast_sub hn, Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one,
    log_mul (by positivity) hp.ne', abs_le]
  have hb := abs_le.mp (choose_bounds hk h)
  have p1 : 0 ≤ (m*p)*p/(1-p) := by positivity
  have p2 : 0 ≤ ((k:ℝ)+1)*p := by positivity
  constructor <;> linarith only [hb,lo',up,p1,p2]

private lemma linear_error {k u : ℝ} (hk : 0 < k) (hu : 0 < u) :
    |k * (1 + log (u/k)) - u| ≤ (k-u)^2/u := by
  have up := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hu hk)) hk.le
  have lo := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (div_pos hu hk)) hk.le
  rw [inv_div, mul_sub, ← mul_div_assoc] at lo
  rw [mul_sub, mul_div_cancel₀ _ hk.ne'] at up
  rw [abs_of_nonpos (by linarith)]
  rw [show (k-u)^2/u = k*k/u - 2*k + u by field_simp; ring]
  linarith

private lemma sharp_stirling (m k : ℕ) (hk : 0 < k) (h : k+1 < m)
    (a c beta : ℝ) (hc : 0 < c) (ha : c < a) (root : degreeRate c a = 1)
    (hbeta : beta * log (a/c) = 1/2)
    (hL : 0 < log m) (h1 : a * log m / m < 1) :
    let L := log m
    let p := a * L / m
    let z := (k:ℝ) - c * L - beta * log L
    |(log (binMass (m-1) p k) + L - z * log (a/c)) +
      (log (Stirling.stirlingSeq k) + log (2 * ((k:ℝ)/L)) / 2)| ≤
      k * ((k:ℝ)+1)/(m-1-k:ℝ) + (m*p)*p/(1-p) + ((k:ℝ)+1)*p + (k-c*L)^2/(c*L) := by
  intro L p z
  have hm : 0 < m := by omega
  have hx := hc.trans ha
  have hl : 0 < L := hL
  have hp : 0 < p := by unfold p; positivity
  have e := log_mass_error hk h p hp h1
  have w := linear_error (by positivity : 0 < (k:ℝ)) (mul_pos hc hl)
  have en := abs_add_le _ _ |>.trans (add_le_add e w)
  rw [show (m:ℝ)*p = a*L by unfold p; field_simp, log_mul hx.ne' hl.ne',
    log_div (by positivity) (by positivity), log_mul hc.ne' hl.ne'] at en
  have de : a - c - c * log (a/c) = 1 := by
    rw [degreeRate,log_div hc.ne' hx.ne'] at root
    rw [log_div hx.ne' hc.ne']
    linarith
  have e1 := congrArg (fun x => L*x) de
  have e2 := congrArg (fun x => log L*x) hbeta
  simp only [mul_one] at e1 e2
  rw [log_div hx.ne' hc.ne'] at e1 e2
  rw [Stirling.log_stirlingSeq_formula, log_div (y := exp 1) (by positivity) (by positivity),log_exp,
    log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity),log_mul (by norm_num : (2:ℝ) ≠ 0)
      (by positivity), log_div (by positivity) hl.ne', log_div hx.ne' hc.ne',
    show (m:ℝ)*p = a*L by unfold p; field_simp]
  unfold z
  refine le_trans (le_of_eq ?_) en
  congr 1
  linarith only [e1,e2]

private lemma sharp_scale (a c beta : ℝ) (hc : 0 < c)
    (k : ℕ → ℕ) (h : ∃ C, ∀ᶠ m : ℕ in atTop, |(k m:ℝ) - (c*log m + beta*log (log m))| ≤ C) :
    let L := fun m : ℕ => log m
    let p := fun m : ℕ => a * L m / m
    Tendsto (fun m : ℕ => (k m:ℝ) * (k m+1:ℝ)/(m-1-k m:ℝ) +
      (m*p m)*p m/(1-p m) + ((k m:ℝ)+1)*p m + (k m-c*L m)^2/(c*L m))
      atTop (𝓝 0) := by
  intro L p
  obtain ⟨C,h⟩ := h
  have kl := window_ratio c beta C (fun m => k m) h
  have log_sq : Tendsto (fun x : ℝ => log x ^ 2 / x) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop (1:ℝ) 0 2 one_ne_zero
  have l2 := log_sq.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have r2 := log_sq.comp logNatTop
  have k1 : Tendsto (fun m : ℕ => ((k m:ℝ)+1)/log m) atTop (𝓝 c) := by
    simpa only [add_div,add_zero] using kl.add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop logNatTop)
  have km : Tendsto (fun m : ℕ => ((k m:ℝ)+1)/m) atTop (𝓝 0) := by
    have z := k1.mul ratio_log_nat_zero
    rw [mul_zero] at z
    apply z.congr'
    filter_upwards [logNatTop.eventually (eventually_gt_atTop 0)] with m hm
    field_simp
  have nearone := (tendsto_const_nhds (x := (1:ℝ))).sub km
  rw [sub_zero] at nearone
  have pz : Tendsto p atTop (𝓝 0) := small_probability a
  have a₁ := ((kl.mul k1).mul l2).div nearone one_ne_zero
  have a₂ := (l2.const_mul (a^2)).div ((tendsto_const_nhds (x := (1:ℝ))).sub pz) (by norm_num)
  have a₃ := (k1.mul l2).const_mul a
  have eta := (bounded_div_zero (fun m => (k m:ℝ) - (c*log m + beta*log (log m)))
    _ ⟨C,h⟩ (Real.tendsto_log_atTop.comp logNatTop)).add_const beta
  have a₄ := ((eta.pow 2).mul r2).div_const c
  have t := ((a₁.add a₂).add a₃).add a₄
  simp only [mul_zero,zero_div,add_zero] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0,logNatTop.eventually (eventually_gt_atTop 0),
    (Real.tendsto_log_atTop.comp logNatTop).eventually (eventually_gt_atTop 0),
    km.eventually (gt_mem_nhds zero_lt_one),pz.eventually (gt_mem_nhds zero_lt_one)] with m hm hl hll hkm hp
  simp only [Pi.div_apply, Function.comp_apply] at *
  have mpos : (0:ℝ) < m := by positivity
  have hden := sub_pos.mpr hp
  have hK : 0 < (m:ℝ)-1-k m := by linarith [(div_lt_one mpos).mp hkm]
  have hK' := sub_pos.mpr hkm
  unfold p L at *
  congr 1
  · congr 1
    · congr 1
      · rw [div_eq_div_iff hK'.ne' hK.ne']
        field_simp
        ring
      · field_simp
    · field_simp
  · field_simp
    ring

theorem rounded_tail (a c beta : ℝ) (hc : 0 < c) (ha : c < a)
    (root : degreeRate c a = 1) (hbeta : beta * log (a/c) = 1/2)
    (k : ℕ → ℕ) (h : ∃ C, ∀ᶠ m : ℕ in atTop, |(k m:ℝ) - (c*log m + beta*log (log m))| ≤ C) :
    Tendsto (fun m : ℕ => (m:ℝ) * binTail (m-1) (a * log m / m) (k m) /
      (a/c)^((k m:ℝ) - c*log m - beta*log (log m))) atTop
        (𝓝 (a/(a-c) / √(2*π*c))) := by
  have err := sharp_scale a c beta hc k h
  obtain ⟨C,h⟩ := h
  have kl := window_ratio c beta C (fun m => k m) h
  have hk : Tendsto (fun m => (k m:ℝ)) atTop atTop := by
    apply (kl.pos_mul_atTop hc logNatTop).congr'
    filter_upwards [logNatTop.eventually (eventually_gt_atTop 0)] with m hm
    exact div_mul_cancel₀ _ hm.ne'
  have kt : Tendsto k atTop atTop := tendsto_natCast_atTop_iff.mp hk
  have ksmall : Tendsto (fun m : ℕ => ((k m:ℝ)+1)/m) atTop (𝓝 0) := by
    have hi := (kl.mul ratio_log_nat_zero).add
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    rw [mul_zero, add_zero] at hi
    apply hi.congr'
    filter_upwards [logNatTop.eventually (eventually_gt_atTop 0)] with m hm
    rw [add_div, ← mul_div_assoc, div_mul_cancel₀ _ hm.ne']
  have big : ∀ᶠ m : ℕ in atTop, k m + 1 < m := by
    filter_upwards [ksmall.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop 0] with m hm h0
    exact_mod_cast (div_lt_one (by positivity : 0 < (m:ℝ))).mp hm
  let z (m : ℕ) := (k m:ℝ)-c*log m-beta*log (log m)
  let p (m : ℕ) := a * log m / m
  let M (m : ℕ) := binMass (m-1) (p m) (k m)
  have hp := (small_probability a).eventually (gt_mem_nhds zero_lt_one)
  have hm := logNatTop.eventually (eventually_gt_atTop 0)
  have he : Tendsto (fun m => (log (M m) + log m - z m * log (a/c)) +
      (log (Stirling.stirlingSeq (k m)) + log (2 * ((k m:ℝ)/log m)) / 2))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ err
    filter_upwards [kt.eventually (eventually_gt_atTop 0),big,hm,hp] with m hkm hb hl h1
    exact sharp_stirling _ _ hkm hb _ _ _ hc ha root hbeta hl h1
  have logpart := ((Stirling.tendsto_stirlingSeq_sqrt_pi.comp kt).log (by positivity)).add
    (((kl.const_mul 2).log (by positivity)).div_const 2)
  have logged := he.sub logpart
  simp only [add_sub_cancel_right,Function.comp_apply, zero_sub] at logged
  have cl : exp (-(log (√π) + log (2*c) / 2)) = 1 / √(2*π*c) := by
    rw [exp_neg,one_div]
    congr 1
    conv_rhs => rw [← exp_log (by positivity : 0 < √(2*π*c))]
    rw [log_sqrt (by positivity),log_sqrt (by positivity),
      log_mul (by positivity : (2:ℝ)*π ≠ 0) hc.ne',log_mul (by norm_num) pi_ne_zero,
      log_mul (by norm_num) hc.ne']
    congr 1
    ring
  have mass := (Real.continuous_exp.tendsto _).comp logged
  simp only [Function.comp_def] at mass
  rw [cl] at mass
  have total := (bin_tail_ratio a c hc ha k kl).mul mass
  rw [mul_one_div] at total
  apply total.congr'
  filter_upwards [big,hm,hp,eventually_gt_atTop 0] with m hkm hl h1 h0
  have hax := hc.trans ha
  have pos : 0 < M m := by
    have cf : 0 < (m-1).choose (k m) := Nat.choose_pos (by omega)
    have p0 : 0 < p m := by unfold p; positivity
    have p1 := sub_pos.mpr (show p m < 1 from h1)
    unfold M binMass
    positivity
  change binTail (m-1) (p m) (k m) / M m * exp (log (M m) + log m - z m * log (a/c)) =
    m * binTail (m-1) (p m) (k m) / (a/c)^z m
  rw [rpow_def_of_pos (by positivity),exp_sub,exp_add,exp_log pos,exp_log (by positivity),
    mul_comm (z m)]
  field_simp

end ClusterCuts

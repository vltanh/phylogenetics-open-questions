module

public import OptimalQuartetRates.Moments

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace OptimalQuartetRates

private lemma dslope_limit {ι : Type*} {l : Filter ι} {g : ℝ → ℝ} {a b : ℝ}
    {x : ι → ℝ} (der : HasDerivAt g b a) (hx : Tendsto x l (nhds a)) :
    Tendsto (fun i => dslope g a (x i)) l (nhds b) := by
  have h := (continuousAt_dslope_same.mpr der.differentiableAt).tendsto.comp hx
  simpa only [Function.comp_def, dslope_same, der.deriv] using h

private lemma root_ratio (p q y : ℝ) (hp : 0 < p) (hq : 0 < q) :
    (p - q) / y / (Real.sqrt p + Real.sqrt q) = (Real.sqrt p - Real.sqrt q) / y := by
  rw [div_right_comm]
  congr 1
  rw [div_eq_iff (by positivity : Real.sqrt p + Real.sqrt q ≠ 0),
    mul_comm, ← sq_sub_sq, Real.sq_sqrt hp.le, Real.sq_sqrt hq.le]

private lemma log_ratio (p q y : ℝ) :
    dslope Real.log 1 (affinity p q) * ((Real.sqrt p - Real.sqrt q) / y)^2 =
      -Real.log (affinity p q) / y^2 := by
  have eq := sub_smul_dslope Real.log 1 (affinity p q)
  rw [smul_eq_mul, Real.log_one, sub_zero] at eq
  rw [← eq, div_pow]
  unfold affinity
  ring

theorem scaled_exponent {ι : Type*} (l : Filter ι) (p q y : ι → ℝ) (b c : ℝ)
    (hb : 0 < b) (hp : Tendsto p l (nhds b)) (hq : Tendsto q l (nhds b))
    (signal : Tendsto (fun i => (p i - q i) / y i) l (nhds c)) :
    Tendsto (fun i => -Real.log (affinity (p i) (q i)) / (y i)^2) l
      (nhds (c^2 / (4*b))) := by
  have roots : Tendsto (fun i => (Real.sqrt (p i) - Real.sqrt (q i)) / y i) l
      (nhds (c / (Real.sqrt b + Real.sqrt b))) := by
    apply (signal.div (hp.sqrt.add hq.sqrt) (by positivity)).congr'
    filter_upwards [hp.eventually (lt_mem_nhds hb), hq.eventually (lt_mem_nhds hb)]
      with i pi qi
    exact root_ratio _ _ _ pi qi
  have aff : Tendsto (fun i => affinity (p i) (q i)) l (nhds 1) := by
    simpa [affinity] using (tendsto_const_nhds (x := (1 : ℝ))).sub ((hp.sqrt.sub hq.sqrt).pow 2)
  have log := dslope_limit (Real.hasDerivAt_log one_ne_zero) aff
  have combined := log.mul (roots.pow 2)
  have sq : (Real.sqrt b + Real.sqrt b)^2 = 4 * b := by
    rw [← two_mul, mul_pow, Real.sq_sqrt hb.le]
    ring
  rw [inv_one, one_mul, div_pow, sq] at combined
  exact combined.congr fun i => log_ratio _ _ _

private lemma star_denominator (a τ : ℝ) (ha : 0 < a) :
    16 * rival a τ 0 = (sister a τ * a)^2 * rateDenominator τ a := by
  have identity : (1 + a) * Real.exp (τ * a) * sister a τ = 1 := by
    unfold sister
    rw [neg_mul, mul_comm τ a, Real.exp_neg]
    field_simp
  have height : sister a τ * a * heightTerm τ a = 1 - sister a τ := by
    unfold heightTerm
    field_simp
    rw [mul_comm τ a] at identity
    linarith
  calc
    _ = 2 * (1 - sister a τ)^2 + 4 * a * sister a τ ^ 2 / (3 + a) := by
      unfold rival
      rw [fourth_simple a τ 0 ha.le]
      simp only [stay, mul_zero, Real.exp_zero]
      ring
    _ = _ := by
      unfold rateDenominator
      rw [← height]
      field_simp

private lemma star_positive (a τ : ℝ) (ha : 0 < a) (hτ : 0 < τ) :
    0 < rival a τ 0 := by
  have u : sister a τ < 1 := by
    rw [sister, div_lt_one (by positivity)]
    exact (Real.exp_lt_one_iff.mpr (by nlinarith : -a*τ < 0)).trans (by linarith)
  have add : 0 ≤ (sister a τ)^2 * (2*a / (3+a)) := by positivity
  unfold rival
  rw [fourth_simple a τ 0 ha.le]
  simp only [stay, mul_zero, Real.exp_zero, one_pow, mul_one]
  nlinarith [sq_pos_of_pos (sub_pos.mpr u)]

private lemma scaled_signal {ι : Type*} (l : Filter ι) (r f : ι → ℝ) (a : ℝ)
    (hr : Tendsto r l (nhds a)) (hf : Tendsto f l (nhdsWithin 0 (Set.Ioi 0))) :
    Tendsto (fun i => (1 - Real.exp (-r i * f i)) / f i) l (nhds a) := by
  have arg : Tendsto (fun i => -r i * f i) l (nhds 0) := by
    simpa using hr.neg.mul (hf.mono_right nhdsWithin_le_nhds)
  have result := hr.mul (dslope_limit (Real.hasDerivAt_exp 0) arg)
  rw [Real.exp_zero, mul_one] at result
  apply result.congr'
  filter_upwards [hf.eventually self_mem_nhdsWithin] with i fi
  have pos : 0 < f i := fi
  have eq := sub_smul_dslope Real.exp 0 (-r i * f i)
  rw [sub_zero, smul_eq_mul, Real.exp_zero] at eq
  rw [eq_div_iff pos.ne']
  linarith

theorem joint_short {ι : Type*} (l : Filter ι) (r f : ι → ℝ) (a τ : ℝ)
    (ha : 0 < a) (hτ : 0 < τ) (hr : Tendsto r l (nhds a))
    (hf : Tendsto f l (nhdsWithin 0 (Set.Ioi 0))) :
    Tendsto (fun i => exponent (r i) τ (f i) / (f i)^2) l (nhds (coefficient τ a)) := by
  have h0 := hf.mono_right nhdsWithin_le_nhds
  have hu : Tendsto (fun i => sister (r i) τ) l (nhds (sister a τ)) :=
    (hr.neg.mul_const τ).rexp.div (hr.const_add 1) (by positivity)
  have hq : Tendsto (fun i => rival (r i) τ (f i)) l (nhds (rival a τ 0)) := by
    have hs : Tendsto (fun i => stay (r i) (f i)) l (nhds (stay a 0)) :=
      ((hr.const_add 1).neg.mul h0).rexp
    have h4 : Tendsto (fun i => fourth (r i) τ (f i)) l (nhds (fourth a τ 0)) := by
      rw [fourth_simple a τ 0 ha.le]
      have coeff := (hr.const_mul 2).div (hr.const_add 3) (by positivity)
      apply ((hu.pow 2).mul ((coeff.mul (hs.pow 2)).const_add 1)).congr'
      filter_upwards [hr.eventually (lt_mem_nhds ha)] with i hi
      exact (fourth_simple _ _ _ (le_of_lt hi)).symm
    exact (((hu.const_mul 2).const_sub 1).add h4).div_const 8
  have hp : Tendsto (fun i => matching (r i) τ (f i)) l (nhds (rival a τ 0)) := by
    have h := hq.add ((hu.mul ((((hr.neg.mul h0).rexp).const_sub 1))).div_const 2)
    simp only [mul_zero, Real.exp_zero, sub_self, zero_div, add_zero] at h
    exact h.congr fun i => by linarith [(split_signal (r i) τ (f i)).1]
  have signal : Tendsto (fun i => (matching (r i) τ (f i) - rival (r i) τ (f i)) / f i)
      l (nhds (sister a τ * a / 2)) := by
    apply ((hu.mul (scaled_signal l r f a hr hf)).div_const 2).congr
    intro i
    rw [(split_signal (r i) τ (f i)).1]
    ring
  have result := scaled_exponent l _ _ f _ _ (star_positive a τ ha hτ) hp hq signal
  have id : (sister a τ * a / 2)^2 / (4 * rival a τ 0) = coefficient τ a := by
    have q := star_positive a τ ha hτ
    have pos : 0 < rateDenominator τ a := by unfold rateDenominator; positivity
    rw [coefficient, div_eq_div_iff (by positivity) pos.ne']
    linarith [star_denominator a τ ha]
  rw [id] at result
  exact result

theorem short_edge_limit (r τ : ℝ) (hr : 0 < r) (hτ : 0 < τ) :
    Tendsto (fun f => exponent r τ f / f^2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (coefficient τ r)) := by
  exact joint_short _ (fun _ => r) id r τ hr hτ tendsto_const_nhds tendsto_id

private lemma fast_decay (c : ℝ) (hc : 0 < c) :
    Tendsto (fun r : ℝ => Real.exp (-r*c)) atTop (nhds 0) := by
  simp only [neg_mul]
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (Tendsto.atTop_mul_const hc tendsto_id))

private lemma fast_fourth_le (r τ f : ℝ) (hr : 0 < r) (hf : 0 < f) :
    0 ≤ fourth r τ f ∧ fourth r τ f ≤ sister r τ ^ 2 * 3 := by
  have ratio : 2*r/(3+r) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have s : stay r f ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have sq : stay r f ^ 2 ≤ 1 := pow_le_one₀ (Real.exp_pos _).le s
  rw [fourth_simple r τ f hr.le]
  constructor
  · unfold stay
    positivity
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  linarith [mul_le_of_le_one_right (by positivity : 0 ≤ 2*r/(3+r)) sq]

theorem high_rate_limit (τ f : ℝ) (hτ : 0 < τ) (hf : 0 < f) :
    Tendsto (fun r => exponent r τ f / sister r τ ^ 2) atTop (nhds (1/2)) := by
  have hu : Tendsto (fun r => sister r τ) atTop (nhds 0) :=
    (fast_decay τ hτ).div_atTop (tendsto_atTop_add_const_left _ 1 tendsto_id)
  have h4 : Tendsto (fun r => fourth r τ f) atTop (nhds 0) := by
    have bound := ((hu.pow 2).mul_const 3)
    norm_num at bound
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds bound
      ((eventually_gt_atTop 0).mono fun r h => (fast_fourth_le r τ f h hf).1)
      ((eventually_gt_atTop 0).mono fun r h => (fast_fourth_le r τ f h hf).2)
  have hq : Tendsto (fun r => rival r τ f) atTop (nhds (1/8)) := by
    simpa [rival] using (((hu.const_mul 2).const_sub 1).add h4).div_const 8
  have hp : Tendsto (fun r => matching r τ f) atTop (nhds (1/8)) := by
    simpa [matching, nonsister] using (((((hu.const_mul 2).const_add 1).sub
      ((hu.mul (fast_decay f hf)).const_mul 4)).add h4).div_const 8)
  have signal : Tendsto (fun r => (matching r τ f - rival r τ f) / sister r τ)
      atTop (nhds (1/2)) := by
    have h := ((fast_decay f hf).const_sub 1).div_const 2
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with r hr
    have u : 0 < sister r τ := by unfold sister; positivity
    rw [(split_signal r τ f).1]
    field_simp
  have result := scaled_exponent atTop _ _ _ _ _ (by norm_num : (0 : ℝ) < 1/8) hp hq signal
  rw [show ((1 : ℝ)/2)^2 / (4*(1/8)) = 1/2 by norm_num] at result
  exact result

end OptimalQuartetRates

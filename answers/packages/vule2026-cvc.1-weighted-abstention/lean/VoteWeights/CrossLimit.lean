module

public import VoteWeights.NetDefs

@[expose] public noncomputable section

namespace VoteWeights

open MeasureTheory ProbabilityTheory Filter Finset Asymptotics
open scoped Topology unitInterval

private def scaledBin (n : ℕ) (p : I) (t s : ℝ) : ProbabilityMeasure ℝ :=
  ⟨(binomial n p).map (fun k : ℕ => ((k : ℝ) - t) / s),
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance⟩

private lemma binChar (n : ℕ) (p : I) (t s u : ℝ) :
    let z := (u : ℂ) * Complex.I / (s : ℂ)
    charFun (scaledBin n p t s : Measure ℝ) u =
      Complex.exp (-t * z) * (1 + (p : ℝ) * (Complex.exp z - 1))^n := by
  intro z
  simp only [scaledBin, ProbabilityMeasure.coe_mk, charFun_apply_real]
  rw [integral_map (by fun_prop) (by fun_prop), integral_binomial, ← Nat.range_succ_eq_Iic]
  rw [show 1 + (p : ℝ) * (Complex.exp z - 1) =
      (p : ℝ) * Complex.exp z + (1 - (p : ℝ)) by ring, add_pow, mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_pow, ← Complex.exp_natCast_mul, Complex.real_smul]
  push_cast
  rw [show (u : ℂ) * ((k - t) / s) * Complex.I =
        -t * z + (k : ℂ) * z by unfold z; ring, Complex.exp_add]
  ring

private lemma charLimit (n : ℕ → ℕ) (p z t : ℕ → ℂ) (L K : ℂ)
    (hp : Tendsto p atTop (𝓝 0)) (hz : Tendsto z atTop (𝓝 0))
    (hL : Tendsto (fun m => (n m * p m - t m) * z m) atTop (𝓝 L))
    (hK : Tendsto (fun m => n m * p m * z m ^ 2) atTop (𝓝 K)) :
    Tendsto (fun m => Complex.exp (-t m * z m) *
      (1 + p m * (Complex.exp (z m) - 1)) ^ n m) atTop (𝓝 (Complex.exp (L + K / 2))) := by
  let y := fun m => p m * (Complex.exp (z m) - 1)
  have hy : Tendsto y atTop (𝓝 0) := by simpa using hp.mul (hz.cexp.sub_const 1)
  have logErr : Tendsto (fun m => (n m : ℂ) * (Complex.log (1+y m) - y m)) atTop (𝓝 0) := by
    have e : (fun m => Complex.exp (z m) - 1) =O[atTop] z := by
      simpa [Function.comp_def] using (Complex.exp_sub_sum_range_isBigO_pow 1).comp_tendsto hz
    apply ((isBigO_refl (fun m => (n m : ℂ)) atTop).mul
      (Complex.log_sub_self_isBigO.comp_tendsto hy)).trans_tendsto
    have q : y =O[atTop] fun m => p m * z m := (isBigO_refl p atTop).mul e
    apply ((isBigO_refl (fun m => (n m : ℂ)) atTop).mul (q.pow 2)).trans_tendsto
    convert (hK.mul hp) using 2 <;> ring
  have expErr : Tendsto (fun m => (Complex.exp (z m) - (1 + z m + z m ^ 2 / 2)) *
      (n m * p m)) atTop (𝓝 0) := by
    have e : (fun m => Complex.exp (z m) - (1 + z m + z m ^ 2 / 2)) =o[atTop]
        fun m => z m ^ 2 := by
      simpa [Finset.sum_range_succ, Nat.factorial, Function.comp_def] using
        (Complex.exp_sub_sum_range_succ_isLittleO_pow 2).comp_tendsto hz
    apply (e.mul_isBigO (isBigO_refl (fun m => n m * p m) atTop)).tendsto_zero_of_tendsto
      (y := K)
    simpa only [mul_comm (z _ ^ 2)] using hK
  have total := ((hL.add (hK.div_const 2)).add expErr).add logErr
  rw [add_zero, add_zero] at total
  apply total.cexp.congr'
  filter_upwards [(tendsto_const_nhds (x := (1 : ℂ)) |>.add hy).eventually_ne
    (show 1 + (0 : ℂ) ≠ 0 by simp)] with m ne
  rw [show (n m * p m - t m) * z m + n m * p m * z m ^ 2 / 2 +
      (Complex.exp (z m) - (1 + z m + z m ^ 2 / 2)) * (n m * p m) +
      n m * (Complex.log (1 + y m) - y m) =
      -t m * z m + n m * Complex.log (1 + y m) by unfold y; ring,
    Complex.exp_add, Complex.exp_natCast_mul, Complex.exp_log ne]



private lemma binIic (n : ℕ) (p : I) (t s : ℝ) (pos : 0 < s) :
    (scaledBin n p t s : Measure ℝ).real (Set.Iic 0) = binTail n p t := by
  simp only [scaledBin, ProbabilityMeasure.coe_mk]
  rw [map_measureReal_apply (by fun_prop) measurableSet_Iic,
    ← integral_indicator_one (by measurability), integral_binomial, ← Nat.range_succ_eq_Iic,
    binTail, Finset.sum_filter]
  apply sum_congr rfl
  intro k _
  simp [Set.indicator, div_le_iff₀ pos, binMass]

lemma bin_scaled_limit (n : ℕ → ℕ) (p t s : ℕ → ℝ) (μ : ℝ) (v : NNReal)
    (pp : ∀ᶠ m in atTop, p m ∈ Set.Icc (0 : ℝ) 1)
    (hp : Tendsto p atTop (𝓝 0)) (hs : Tendsto s atTop atTop)
    (hμ : Tendsto (fun m => ((n m : ℝ) * p m - t m) / s m) atTop (𝓝 μ))
    (hv : Tendsto (fun m => (n m : ℝ) * p m / s m ^ 2) atTop (𝓝 (v : ℝ)))
    (null : gaussianReal μ v {0} = 0) :
    Tendsto (fun m => binTail (n m) (p m) (t m)) atTop
      (𝓝 ((gaussianReal μ v).real (Set.Iic 0))) := by
  let q : ℕ → I := fun m => if h : p m ∈ Set.Icc (0 : ℝ) 1 then ⟨p m, h⟩ else 0
  have eq : ∀ᶠ m in atTop, (q m : ℝ) = p m := by
    filter_upwards [pp] with m h using by simp only [q, dite_eq_left h]
  let M := fun m => scaledBin (n m) (q m) (t m) (s m)
  let N : ProbabilityMeasure ℝ := ⟨gaussianReal μ v, inferInstance⟩
  have weak : Tendsto M atTop (𝓝 N) := by
    apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
    intro u
    let z := fun m => (u : ℂ) * Complex.I / (s m : ℂ)
    have hz : Tendsto z atTop (𝓝 0) := by
      simpa [z, div_eq_mul_inv] using
        ((tendsto_inv_atTop_zero.comp hs).ofReal.const_mul ((u : ℂ) * Complex.I))
    have hL : Tendsto (fun m => (n m * (p m : ℂ) - t m) * z m) atTop
        (𝓝 ((u : ℂ) * μ * Complex.I)) := by
      apply ((hμ.ofReal.const_mul (u : ℂ)).mul_const Complex.I).congr
      intro m
      dsimp [z]
      push_cast
      ring
    have hK : Tendsto (fun m => n m * (p m : ℂ) * z m ^ 2) atTop
        (𝓝 (-((v : ℝ) : ℂ) * u ^ 2)) := by
      apply (hv.ofReal.neg.mul_const ((u : ℂ)^2)).congr
      intro m
      dsimp [z]
      rw [div_pow, mul_pow, Complex.I_sq]
      push_cast
      ring
    simp only [N, ProbabilityMeasure.coe_mk, charFun_gaussianReal, sub_eq_add_neg,
      ← neg_div, ← neg_mul]
    apply (charLimit n (fun m => (p m : ℂ)) z (fun m => (t m : ℂ)) _ _
      (by simpa using hp.ofReal) hz hL hK).congr'
    filter_upwards [eq] with m h
    unfold M
    rw [binChar, h]
  have bd : (N : Measure ℝ) (frontier (Set.Iic 0)) = 0 := by
    rw [frontier_Iic]
    exact null
  have conv := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' weak bd
  apply ((ENNReal.tendsto_toReal (measure_ne_top (N : Measure ℝ) (Set.Iic 0))).comp conv).congr'
  filter_upwards [eq, hs.eventually (eventually_gt_atTop 0)] with m h pos
  change (scaledBin (n m) (q m) (t m) (s m) : Measure ℝ).real (Set.Iic 0) = _
  rw [binIic _ _ _ _ pos, h]


lemma logNatTop : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma bounded_div_zero (x y : ℕ → ℝ) (hx : ∃ C : ℝ, ∀ᶠ m in atTop, |x m| ≤ C)
    (hy : Tendsto y atTop atTop) :
    Tendsto (fun m => x m / y m) atTop (𝓝 0) := by
  obtain ⟨C, hc⟩ := hx
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun m => norm_nonneg _) _ (hy.const_div_atTop C)
  filter_upwards [hc, hy.eventually (eventually_gt_atTop 0)] with m hm h
  simpa [Real.norm_eq_abs, abs_div, abs_of_pos h] using div_le_div_of_nonneg_right hm h.le

lemma log_ratio (x : ℕ → ℝ) (a : ℝ)
    (hx : ∃ C : ℝ, ∀ᶠ m in atTop, |x m - a * Real.log (m : ℝ)| ≤ C) :
    Tendsto (fun m => x m / Real.log (m : ℝ)) atTop (𝓝 a) := by
  have l := bounded_div_zero (fun m => x m - a * Real.log (m : ℝ)) _ hx logNatTop
  rw [← zero_add a]
  apply (l.add_const a).congr'
  filter_upwards [logNatTop.eventually (eventually_gt_atTop 0)] with m hm
  field_simp
  ring

private lemma halfNormal : (gaussianReal 0 1).real (Set.Iic 0) = 1 / 2 := by
  have : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (by simp)
  have eq : (gaussianReal 0 1).real (Set.Iic 0) = (gaussianReal 0 1).real (Set.Ici 0) := by
    have h := map_measureReal_apply (μ := gaussianReal 0 1)
      (f := fun x : ℝ => -x) (by fun_prop) (measurableSet_Iic (a := 0))
    rw [gaussianReal_map_neg, neg_zero] at h
    rw [h]
    congr 1
    ext x
    simp
  have c := probReal_compl_eq_one_sub (μ := gaussianReal 0 1) (measurableSet_Iic (a := 0))
  rw [Set.compl_Iic, measureReal_congr Ioi_ae_eq_Ici] at c
  linarith

theorem bin_log_limit (n : ℕ → ℕ) (p t : ℕ → ℝ) (x c : ℝ) (hc : 0 < c)
    (pp : ∀ᶠ m in atTop, p m ∈ Set.Icc (0 : ℝ) 1)
    (hp : Tendsto p atTop (𝓝 0))
    (mean : ∃ C : ℝ, ∀ᶠ m in atTop, |(n m : ℝ) * p m - x * Real.log (m : ℝ)| ≤ C)
    (thresh : ∃ C : ℝ, ∀ᶠ m in atTop, |t m - c * Real.log (m : ℝ)| ≤ C) :
    Tendsto (fun m => binTail (n m) (p m) (t m)) atTop
      (𝓝 (if x < c then 1 else if x = c then 1 / 2 else 0)) := by
  have ratio := log_ratio (fun m => (n m : ℝ) * p m) x mean
  by_cases he : x = c
  · subst x
    let s := fun m : ℕ => Real.sqrt (c * Real.log (m : ℝ))
    have hs : Tendsto s atTop atTop := Real.tendsto_sqrt_atTop.comp
      (logNatTop.const_mul_atTop hc)
    have shift := bounded_div_zero (fun m => (n m : ℝ) * p m - t m) s (by
      obtain ⟨A, ha⟩ := mean
      obtain ⟨B, hb⟩ := thresh
      refine ⟨A+B, ?_⟩
      filter_upwards [ha,hb] with m h g
      rw [abs_le] at h g ⊢
      constructor <;> linarith) hs
    have var : Tendsto (fun m => (n m : ℝ) * p m / (s m)^2) atTop (𝓝 ((1 : NNReal) : ℝ)) := by
      have l := ratio.div_const c
      rw [div_self hc.ne'] at l
      simp only [NNReal.coe_one]
      apply l.congr
      intro m
      rw [show s m ^ 2 = _ from Real.sq_sqrt (mul_nonneg hc.le (Real.log_natCast_nonneg m)),
        div_div, mul_comm c]
    have : NullSingletonClass (gaussianReal 0 1) :=
      nullSingletonClass_gaussianReal (by simp)
    simpa [halfNormal] using bin_scaled_limit n p t s 0 1 pp hp hs shift var (measure_singleton _)
  · have shift := ratio.sub (log_ratio t c thresh)
    simp only [← sub_div] at shift
    have var : Tendsto (fun m => (n m : ℝ) * p m / (Real.log (m : ℝ))^2) atTop
        (𝓝 ((0 : NNReal) : ℝ)) := by
      simpa [sq, div_div] using ratio.div_atTop logNatTop
    have neq : x - c ≠ 0 := sub_ne_zero.mpr he
    have l := bin_scaled_limit n p t _ (x - c) 0 pp hp logNatTop shift var
      (by simp [gaussianReal_zero_var, Set.indicator, neq])
    by_cases h : x < c
    · simpa [h, gaussianReal_zero_var, measureReal_def, Measure.dirac_apply, Set.indicator,
        sub_nonpos.mpr h.le] using l
    · have gt := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm he)
      simpa [h, he, gaussianReal_zero_var, measureReal_def, Measure.dirac_apply, Set.indicator,
        not_le.mpr (sub_pos.mpr gt)] using l

end VoteWeights

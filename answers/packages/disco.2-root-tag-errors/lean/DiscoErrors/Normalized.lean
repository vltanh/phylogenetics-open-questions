module

public import DiscoErrors.Model

@[expose] public section

namespace DiscoErrors

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

private lemma score_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} (X : Fin m → Ω → Bool × Bool)
    (meas : ∀ i, Measurable (X i)) (indep : iIndepFun X μ)
    (q : Bool × Bool → ℤ) (c d : ℝ) (hc : 0 < c) (hu : c ≤ 1)
    (hm : ∀ i, (∫ z, c ^ q (X i z) ∂μ) = d) :
    (μ {z | (∑ i, q (X i z)) ≤ 0}).toReal ≤ d ^ m := by
  let S := {z | (∑ i, q (X i z)) ≤ 0}
  have hs : MeasurableSet S := measurableSet_le
    (Finset.measurable_fun_sum _ fun i _ => (measurable_of_finite q).comp (meas i))
    measurable_const
  let F := fun y : Fin m → Bool × Bool => ∏ i, c ^ q (y i)
  let Y := fun z i => X i z
  have hf : Integrable (F ∘ Y) μ :=
    Integrable.comp_measurable Integrable.of_finite (Measurable.of_eval meas)
  have hfactor (z : Ω) (s : Finset (Fin m)) :
      (∏ i ∈ s, c ^ q (X i z)) = c ^ (∑ i ∈ s, q (X i z)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ hc.ne']
  have hlt : S.indicator (fun _ => (1 : ℝ)) ≤ F ∘ Y := by
    intro z
    change _ ≤ ∏ i, c ^ q (X i z)
    rw [hfactor]
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]
      exact one_le_zpow_of_nonpos₀ hc hu hz
    · rw [Set.indicator_of_notMem hz]
      exact (zpow_pos hc _).le
  have hi := integral_mono ((integrable_const _).indicator hs) hf hlt
  rw [integral_indicator_const _ hs, smul_eq_mul, mul_one] at hi
  change μ.real S ≤ ∫ z, ∏ i, c ^ q (X i z) ∂μ at hi
  rw [indep.integral_fun_prod_comp (f := fun _ x => c ^ q x)
    (fun i => (meas i).aemeasurable) (fun _ => (measurable_of_finite _).aestronglyMeasurable)] at hi
  simpa only [S, measureReal_def, hm, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hi

private lemma sign_transform {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (G E : Ω → Bool) (meas : Measurable fun z => (G z, E z))
    (disjoint : ∀ z, G z = true → E z = false) (g e c : ℝ)
    (good : (μ {z | G z = true}).toReal = g)
    (bad : (μ {z | E z = true}).toReal = e) :
    (∫ z, c ^ (if G z then (1 : ℤ) else if E z then -1 else 0) ∂μ) =
      1 + g * (c - 1) + e * (c⁻¹ - 1) := by
  have hg : MeasurableSet {z | G z = true} := measurableSet_eq_fun meas.fst measurable_const
  have he : MeasurableSet {z | E z = true} := measurableSet_eq_fun meas.snd measurable_const
  have h (z : Ω) :
      c ^ (if G z then (1 : ℤ) else if E z then -1 else 0) =
      1 + {w | G w = true}.indicator (fun _ => c - 1) z +
        {w | E w = true}.indicator (fun _ => c⁻¹ - 1) z := by
    by_cases a : G z = true
    · simp [Set.indicator, a, disjoint z a]
    · by_cases b : E z = true <;> simp [Set.indicator, a, b]
  simp_rw [h]
  have h1 := (integrable_const (μ := μ) (c - 1)).indicator hg
  have h2 := (integrable_const (μ := μ) (c⁻¹ - 1)).indicator he
  rw [integral_add ((integrable_const (1 : ℝ)).fun_add h1) h2, integral_add (integrable_const _) h1,
    integral_indicator_const _ hg, integral_indicator_const _ he, integral_const]
  simp [smul_eq_mul, measureReal_def, good, bad]

/-- Theorem 2, the common three-point envelope for all rivals on one quartet. -/
theorem normalizedTail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (m : ℕ) (G E : Fin m → Ω → Bool)
    (meas : ∀ i, Measurable (fun z => (G i z, E i z)))
    (indep : iIndepFun (fun i z => (G i z, E i z)) μ)
    (disjoint : ∀ i z, G i z = true → E i z = false)
    (g e : ℝ) (nonneg : 0 ≤ e) (margin : e < g) (mass : g+e ≤ 1)
    (good : ∀ i, (μ {z | G i z = true}).toReal = g)
    (bad : ∀ i, (μ {z | E i z = true}).toReal = e) :
    (μ {z | (∑ i, (if G i z then (1 : ℤ) else if E i z then -1 else 0)) ≤ 0}).toReal
      ≤ (1 - (Real.sqrt g - Real.sqrt e)^2)^m := by
  have markov (c : ℝ) (hc : 0 < c) (hu : c ≤ 1) :
      (μ {z | (∑ i, (if G i z then (1 : ℤ) else if E i z then -1 else 0)) ≤ 0}).toReal
        ≤ (1 + g * (c - 1) + e * (c⁻¹ - 1)) ^ m :=
    score_bound μ _ meas indep (fun b => if b.1 then 1 else if b.2 then -1 else 0) c _ hc hu
      (fun i => sign_transform μ (G i) (E i) (meas i) (disjoint i) g e c (good i) (bad i))
  have hg := nonneg.trans_lt margin
  rcases nonneg.eq_or_lt with h | he
  · subst e
    have lim : Tendsto (fun c : ℝ => (1 + g * (c - 1)) ^ m) (𝓝[>] 0)
        (𝓝 ((1 + g * (0 - 1)) ^ m)) :=
      (show Continuous (fun c : ℝ => (1 + g * (c - 1)) ^ m) by fun_prop).continuousWithinAt
    simp only [Real.sqrt_zero, sub_zero, Real.sq_sqrt hg.le]
    simp only [zero_sub, mul_neg, mul_one, ← sub_eq_add_neg] at lim
    apply ge_of_tendsto lim
    filter_upwards [Ioc_mem_nhdsGT hg] with c h
    simpa using markov c h.1 (h.2.trans (by linarith))
  · have hs := Real.sqrt_pos_of_pos hg
    have ht := Real.sqrt_pos_of_pos he
    have hq := markov (Real.sqrt e / Real.sqrt g) (div_pos ht hs)
      ((div_le_one hs).mpr (Real.sqrt_le_sqrt margin.le))
    refine hq.trans_eq ?_
    congr 1
    rw [inv_div, mul_sub, mul_sub, ← mul_div_assoc, ← mul_div_assoc,
      show g * Real.sqrt e / Real.sqrt g = Real.sqrt g * Real.sqrt e by
        rw [div_eq_iff hs.ne']
        nlinarith [congrArg (fun x => x * Real.sqrt e) (Real.sq_sqrt hg.le)],
      show e * Real.sqrt g / Real.sqrt e = Real.sqrt g * Real.sqrt e by
        rw [div_eq_iff ht.ne']
        nlinarith [congrArg (fun x => x * Real.sqrt g) (Real.sq_sqrt he.le)]]
    nlinarith [Real.sq_sqrt hg.le, Real.sq_sqrt he.le]

end DiscoErrors

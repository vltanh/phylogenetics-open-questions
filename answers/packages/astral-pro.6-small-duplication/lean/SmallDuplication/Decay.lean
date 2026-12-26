module
public import SmallDuplication.LowILS

@[expose] public noncomputable section

open MeasureTheory Filter Topology

namespace SmallDuplication

private lemma gap_product {r : ℕ} (s : Finset (Fin r)) (f : Fin r → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hl : ∀ i, f i ≤ 1) :
    1 - ∏ i ∈ s, (1 - f i) ≤ ∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    calc
      _ = f i + (1 - f i) * (1 - ∏ j ∈ s, (1 - f j)) := by ring
      _ ≤ f i + (1 - f i) * ∑ j ∈ s, f j := by gcongr; exact sub_nonneg.mpr (hl i)
      _ ≤ _ := by
        exact add_le_add le_rfl (mul_le_of_le_one_left
          (Finset.sum_nonneg fun j _ => hf j) (sub_le_self _ (hf i)))

theorem complete_sorting_conditioning {Ω : Type} [MeasurableSpace Ω]
    (law : Measure Ω) [IsProbabilityMeasure law] (sorted daughterBounds : Set Ω)
    (hSorted : MeasurableSet sorted) (hBounds : MeasurableSet daughterBounds)
    (hImplies : sorted ⊆ daughterBounds) (hPositive : 0 < (law daughterBounds).toReal)
    {r : ℕ} (integrated : Fin r → ℝ) (hIntegrated : ∀ i, 0 ≤ integrated i)
    (hProduct : (law sorted).toReal = ∏ i, (1 - Real.exp (-integrated i))) :
    1 - (law (sorted ∩ daughterBounds)).toReal / (law daughterBounds).toReal ≤
      min 1 (∑ i, Real.exp (-integrated i)) := by
  have _ := hSorted.inter hBounds
  rw [Set.inter_eq_self_of_subset_left hImplies]
  refine le_min (sub_le_self _ (div_nonneg ENNReal.toReal_nonneg hPositive.le)) ?_
  refine (sub_le_sub_left (le_div_self ENNReal.toReal_nonneg hPositive
    measureReal_le_one) 1).trans ?_
  rw [hProduct]
  exact gap_product _ _ (fun i => (Real.exp_pos _).le)
    (fun i => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hIntegrated i)))

theorem poisson_gap_expectation (r gamma t : ℝ) (hr : 0 ≤ r) (hg : 0 < gamma)
    (ht : 0 < t) :
    poissonGapDecay r gamma t =
      Real.exp (-(r + gamma) * t) +
      2 * r * (∫ u in (0 : ℝ)..t, Real.exp (-(r + gamma) * u)) +
      r^2 * (∫ u in (0 : ℝ)..t, (t - u) * Real.exp (-(r + gamma) * u)) := by
  let c := r + gamma
  have hc : 0 < c := by unfold c; positivity
  have d (x : ℝ) : HasDerivAt (fun u => Real.exp (-c * u)) (Real.exp (-c * x) * -c) x :=
    ((hasDerivAt_id' x).const_mul (-c) |>.exp).congr_deriv (by simp)
  have h₁ : (∫ u in (0 : ℝ)..t, Real.exp (-c * u)) =
      -Real.exp (-c * t) / c - -Real.exp (-c * 0) / c := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun x => -Real.exp (-c * x) / c) ht.le
    · exact Continuous.continuousOn (by fun_prop)
    · intro x _
      convert (d x).neg.div_const c using 1
      field_simp
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  have h₂ : (∫ u in (0 : ℝ)..t, (t - u) * Real.exp (-c * u)) =
      ((t - t) / c + 1 / c^2) * Real.exp (-c * t) -
      ((0 - t) / c + 1 / c^2) * Real.exp (-c * 0) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun x => ((x - t) / c + 1 / c^2) * Real.exp (-c * x)) ht.le
    · exact Continuous.continuousOn (by fun_prop)
    · intro x _
      convert ((((hasDerivAt_id' x).sub_const t).div_const c).add_const (1/c^2)).mul (d x)
        using 1
      field_simp
      ring
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [h₁, h₂]
  simp only [poissonGapDecay, c, mul_zero, Real.exp_zero]
  ring

private lemma single_gap_limit (r t : ℝ) (ht : 0 < t) :
    Tendsto (fun gamma => poissonGapDecay r gamma t) atTop (𝓝 0) := by
  have hc : Tendsto (fun gamma => r + gamma) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  have he : Tendsto (fun gamma => Real.exp (-(r + gamma) * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (hc.atTop_mul_const ht)
  have ha := (tendsto_const_nhds (x := (1 : ℝ))).sub he
  have hb := (tendsto_const_nhds (x := 2*r) |>.mul ha).div_atTop hc
  have hq := (tendsto_const_nhds (x := t) |>.div_atTop hc).sub
    (ha.div_atTop ((tendsto_pow_atTop (n := 2) (by decide)).comp hc))
  simpa only [poissonGapDecay, Function.comp_def, sub_zero, mul_zero, add_zero] using
    (he.add hb).add (tendsto_const_nhds (x := r^2) |>.mul hq)

private lemma path_gap_limit (r : ℝ) (p : List ℝ) (pos : ∀ t ∈ p, 0 < t) :
    Tendsto (fun gamma => (p.map (poissonGapDecay r gamma)).sum) atTop (𝓝 0) := by
  induction p with
  | nil => simp
  | cons t p ih =>
    simpa using (single_gap_limit r t (pos t (by simp))).add
      (ih (fun u hu => pos u (List.mem_cons_of_mem _ hu)))

theorem low_ils_region_nonempty {n : ℕ} (D : Distances n) (R : Rates)
    (P : CalendarPaths n) (hp : ValidParameters D R)
    (hLoss : R.loss * D.height * (secondBound D R + physicalCopyMean D R) < 1) :
    ∃ gamma : ℝ, 0 < gamma ∧ 0 < fastMargin D R P gamma := by
  have hgap : Tendsto (pathGapBound D R P) atTop (𝓝 0) := by
    have hsum := tendsto_finsetSum (a := fun _ : Fin n => (0 : ℝ))
      (f := fun x gamma => Real.exp (R.duplication * D.path x) *
        ((P.path x).map (poissonGapDecay (2 * R.duplication) gamma)).sum) Finset.univ
      (fun x _ => by
        simpa using (tendsto_const_nhds (x := Real.exp (R.duplication * D.path x)) |>.mul
          (path_gap_limit (2 * R.duplication) (P.path x) (P.positive x))))
    unfold pathGapBound
    simpa using hsum
  have hroot := (tendsto_const_nhds (x := secondBound D R + 2 * physicalCopyMean D R + 1)
    |>.mul hgap).sqrt
  have hpos : Tendsto (fastMargin D R P) atTop
      (𝓝 (1 - R.loss * D.height * (secondBound D R + physicalCopyMean D R))) := by
    unfold fastMargin
    simpa using (tendsto_const_nhds
      (x := 1 - R.loss * D.height * (secondBound D R + physicalCopyMean D R)) |>.sub hroot)
  exact (((eventually_gt_atTop R.duplication).mono fun _ hx => hp.duplication_nonneg.trans_lt hx).and (hpos.eventually (lt_mem_nhds (sub_pos.mpr hLoss)))).exists

end SmallDuplication

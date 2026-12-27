module

public import CalibratedDates.SampleDefs

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace CalibratedDates

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {Ω I A J : Type*} [MeasurableSpace Ω] [Fintype I]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {w : I → ℝ} {Y : I → Ω → A} {S : A → A} {f : J → A → ℝ}
variable {μ : (A → ℝ) → ℝ} {ρ : ℝ}

omit [IsProbabilityMeasure P] in
theorem scale_positive (h : Sampling P w Y S f μ ρ) : 0 < scale w := by
  have hm : 0 < ∑ i, w i := h.unit.symm ▸ zero_lt_one
  obtain ⟨i, hi, hp⟩ := (sum_pos_iff_of_nonneg (fun i _ => h.nonneg i)).mp hm
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i, hi, sq_pos_of_pos hp⟩

private theorem coordinate_tail (h : Sampling P w Y S f μ ρ) (r : ℝ) (hr : 0 ≤ r) (j : J × Bool) :
    P.real {z | r < |estimate w Y S f z j - mean ρ S μ f j|} ≤ 2 * Real.exp (-2*r^2 / scale w) := by
  let G (i : I) (z : Ω) := w i * score S f j (Y i z)
  let g (i : I) z := G i z - ∫ z', G i z' ∂P
  let c (i : I) := (‖w i‖₊ / 2)^2
  have hi : iIndepFun g P :=
    (h.independent j).comp (fun i x => w i * x - ∫ z', G i z' ∂P) (fun _ => by fun_prop)
  have hs (i : I) : HasSubgaussianMGF (g i) (c i) P := by
    have hm : Measurable (G i) := (h.measured i j).const_mul _
    have hx : ∀ᵐ z ∂P, G i z ∈ Set.Icc 0 (w i) := by
      filter_upwards with z
      have hz : score S f j (Y i z) ∈ Set.Icc 0 1 := by
        unfold score
        split <;> exact h.test _ _
      exact ⟨mul_nonneg (h.nonneg i) hz.1, mul_le_of_le_one_right (h.nonneg i) hz.2⟩
    simpa only [sub_zero, c] using hasSubgaussianMGF_of_mem_Icc hm.aemeasurable hx
  have hh := HasSubgaussianMGF.sum_of_iIndepFun hi (s := univ) (c := c) fun i _ => hs i
  let Z (z : Ω) := ∑ i, g i z
  have he (z : Ω) : Z z = estimate w Y S f z j - mean ρ S μ f j := by
    simp only [Z, g, G, sum_sub_distrib, integral_const_mul, estimate, h.law, ← sum_mul, h.unit, one_mul]
  have hcover : {z | r < |estimate w Y S f z j - mean ρ S μ f j|} ⊆
      {z | r ≤ Z z} ∪ {z | r ≤ (-Z) z} := by
    intro z hz
    change r < |estimate w Y S f z j - mean ρ S μ f j| at hz
    rw [← he z] at hz
    rcases lt_abs.mp hz with hpos | hneg
    · exact Or.inl hpos.le
    · exact Or.inr hneg.le
  refine (measureReal_mono hcover).trans ((measureReal_union_le _ _).trans
    ((add_le_add (hh.measure_ge_le hr) (hh.neg.measure_ge_le hr)).trans_eq ?_))
  rw [← two_mul]
  have hc : (↑(∑ i, c i) : ℝ) = scale w / 4 := by
    rw [NNReal.coe_sum, scale, sum_div]
    refine sum_congr rfl fun i _ => ?_
    simp only [c, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat,
      coe_nnNorm, Real.norm_of_nonneg (h.nonneg i)]
    ring
  rw [hc]
  congr 2
  have hv := scale_positive h
  field_simp
  ring

theorem uniform_error [Fintype J] (h : Sampling P w Y S f μ ρ) (r : ℝ) (hr : 0 ≤ r) :
    P.real {z | ¬ Accurate (estimate w Y S f z) (mean ρ S μ f) r} ≤ risk J w r := by
  let A (e : J × Bool) := {z | r < |estimate w Y S f z e - mean ρ S μ f e|}
  have hsub : {z | ¬ Accurate (estimate w Y S f z) (mean ρ S μ f) r} ⊆ ⋃ e, A e := by
    intro z hz
    simp only [Set.mem_ofPred_eq, Accurate] at hz
    push Not at hz
    obtain ⟨j, e⟩ := hz
    exact Set.mem_iUnion.mpr ⟨j, e⟩
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le A).trans
    ((sum_le_sum (fun i _ => coordinate_tail h r hr i)).trans_eq ?_))
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, Nat.cast_ofNat, nsmul_eq_mul, Nat.cast_mul, risk]
  ring


variable [Fintype J]
/-- The error radius inverts the simultaneous risk bound. -/
theorem calibrate [Nonempty J] (hv : 0 < scale w)
    {α : ℝ} (hα : 0 < α) (h1 : α ≤ 1) :
    risk J w (radius J w α) = α := by
  let m := 4 * (Fintype.card J : ℝ)
  have hj : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos (α := J)
  have hm : 1 ≤ m := by
    unfold m
    linarith
  have hl := Real.log_nonneg ((one_le_div hα).mpr (h1.trans hm))
  have ha : 0 < m / α := lt_of_lt_of_le zero_lt_one ((one_le_div hα).mpr (h1.trans hm))
  have he : -2 * (radius J w α)^2 / scale w = -Real.log (m / α) := by
    change -2 * (Real.sqrt (scale w / 2 * Real.log (m / α)))^2 / scale w = _
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  change m * Real.exp (-2 * (radius J w α)^2 / scale w) = _
  rw [he, Real.exp_neg, Real.exp_log ha]
  have hm0 := zero_lt_one.trans_le hm
  field_simp

end CalibratedDates

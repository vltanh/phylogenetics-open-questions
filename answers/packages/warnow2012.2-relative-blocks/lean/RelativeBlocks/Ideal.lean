module
public import RelativeBlocks.IdealMoment
public import RelativeBlocks.Grid

@[expose] public noncomputable section

open scoped BigOperators Topology
open RelativeBlocks Finset MeasureTheory ProbabilityTheory Filter

namespace RelativeBlocksProof

lemma bin_indep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {v F : ℝ} (h : families μ X v F) (k b : ℕ)
    {i j : ℕ} (hij : i ≠ j) :
    IndepFun (fun w => block X k b w i ^ 2) (fun w => block X k b w j ^ 2) μ := by
  have hh := h.1.indepFun_finset₀ _ _ (bin_disjoint k b hij)
    (fun i => (h.2.1 i).aestronglyMeasurable.aemeasurable)
  have hi := hh.comp (φ := fun f => (∑ a, f a)^2) (ψ := fun f => (∑ a, f a)^2)
    (by fun_prop) (by fun_prop)
  have eq (l : ℕ) (w : Ω) : ∑ a : bin k b l, X (a:ℕ) w = block X k b w l :=
    sum_coe_sort (bin k b l) (fun i => X i w)
  simpa only [Function.comp_def,eq] using hi

lemma bin_L2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {v F : ℝ} (h : families μ X v F) (k b i : ℕ) :
    MemLp (fun w => block X k b w i ^ 2) 2 μ :=
  squareLp (memLp_finsetSum _ (fun j _ => h.2.1 j))

/-- `lem:ideal` Mean and variance of ideal squared sums at a deterministic bin count. -/
theorem ideal_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {v F : ℝ} (h : families μ X v F) (k b : ℕ) (hb : 0 < b) :
    (∫ w, ideal X k b w ∂μ) = k*v ∧
      Var[ideal X k b; μ] ≤ (F+3*v^2) * (k*((k:ℝ)/b + 1)) := by
  let Z := fun i w => block X k b w i ^ 2
  have hZ (i) : MemLp (Z i) 2 μ := bin_L2 h k b i
  have he (i) : (∫ w, Z i w ∂μ) = ((bin k b i).card:ℝ) * v :=
    (family_moments h (bin k b i)).2.1
  have hv (i) : Var[Z i; μ] ≤ (F+3*v^2) * ((bin k b i).card:ℝ)^2 := by
    refine (variance_le_expectation_sq (hZ i).aestronglyMeasurable).trans ?_
    simp only [Z,Pi.pow_apply,← pow_mul]
    exact fourth_bound h (bin k b i)
  constructor
  · change (∫ w, ∑ i ∈ range b, Z i w ∂μ) = _
    rw [integral_finsetSum _ (fun i _ => (hZ i).integrable (by norm_num))]
    simp only [he, ← sum_mul,bin_total k b hb]
  · have hid : ideal X k b = ∑ i ∈ range b, Z i := by
      ext w; simp [Finset.sum_apply,ideal,energy,Z]
    rw [hid,IndepFun.variance_sum (fun i _ => hZ i) (fun _ _ _ _ hij => bin_indep h k b hij)]
    refine (sum_le_sum fun i _ => hv i).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (bin_cost k b hb)
      (add_nonneg (family_nonneg h) (by positivity))

/-- `lem:ideal` A deviation bound for the ideal energy per family. -/
theorem ideal_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {v F : ℝ} (h : families μ X v F)
    (k b : ℕ) (hk : 0 < k) (hb : 0 < b) (ε : ℝ) (he : 0 < ε) :
    μ.real {w | ε ≤ |ideal X k b w / k - v|} ≤
      (F+3*v^2) / ε^2 * (1/(b:ℝ) + 1/(k:ℝ)) := by
  have hk' : 0 < (k:ℝ) := by positivity
  have hl : MemLp (ideal X k b) 2 μ :=
    memLp_finsetSum (f := fun i w => block X k b w i ^ 2) (range b) fun i _ => bin_L2 h k b i
  obtain ⟨hm,hv⟩ := ideal_moments h k b hb
  have hc := meas_ge_le_variance_div_sq hl (mul_pos he hk')
  rw [hm] at hc
  refine (measureReal_mono ?_).trans ((ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) hc).trans ?_)
  · intro w hw
    change ε ≤ |ideal X k b w / k - v| at hw
    change ε * (k:ℝ) ≤ |ideal X k b w - k*v|
    rw [← le_div_iff₀ hk',← abs_of_pos hk', ← abs_div]
    simp only [abs_of_pos hk',sub_div, mul_div_cancel_left₀ _ hk'.ne']
    exact hw
  · refine (div_le_div_of_nonneg_right hv (sq_nonneg _)).trans_eq ?_
    field_simp


end RelativeBlocksProof

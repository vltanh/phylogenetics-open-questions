module

public import StarStickiness.Radial

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology Classical

variable {E I X Ω : Type*} [Fintype E] [Nonempty E] [Fintype I] [Fintype X] [DecidableEq X] [MeasurableSpace Ω]

omit [Fintype E] [Nonempty E] in
theorem lower_tail (μ : Measure Ω) [IsProbabilityMeasure μ]
    (law : Measure (E → ℝ)) (data : ℕ → Ω → E → ℝ) (hm : ∀ i, MeasurePreserving (data i) μ law)
    (hind : Pairwise fun i j => IndepFun (data i) (data j) μ)
    {f : (E → ℝ) → ℝ} (hf : scoreTest law f) {m : ℕ} (hpos : 0 < m) :
    μ {ω | (∑ i ∈ range m, f (data i ω)) ≤ 0} ≤
      ENNReal.ofReal (variance f law / (∫ y, f y ∂law)^2 / m) := by
  let X := fun i => f ∘ data i
  obtain ⟨hf,hf',h⟩ := hf
  have hi (i : ℕ) : MemLp (X i) 2 μ := hf'.comp_measurePreserving (hm i)
  have hm' (i : ℕ) : (∫ ω, X i ω ∂μ) = ∫ y, f y ∂law := by
    simp only [X,Function.comp_apply]
    rw [← integral_map (hm i).measurable.aemeasurable hf.aestronglyMeasurable,(hm i).map_eq]
  have hmean : (∫ ω, ∑ i ∈ range m, X i ω ∂μ) = m * ∫ y, f y ∂law := by
    rw [integral_finsetSum _ (fun i _ => (hi i).integrable (by norm_num))]
    simp [hm']
  have hp (i : ℕ) : variance (X i) μ = variance f law :=
    (hm i).variance_fun_comp hf.aemeasurable
  have hv : variance (fun ω => ∑ i ∈ range m, X i ω) μ = m * variance f law := by
    have he : (fun ω => ∑ i ∈ range m, X i ω) = ∑ i ∈ range m, X i := by ext; simp
    rw [he,IndepFun.variance_sum (fun i _ => hi i)
      (fun _ _ _ _ hij => (hind hij).comp hf hf)]
    simp [hp]
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast hpos
  have ht := meas_ge_le_variance_div_sq (memLp_finsetSum (range m) (fun i _ => hi i))
    (mul_pos hmpos h)
  rw [hmean,hv,show m * variance f law / (m * ∫ y, f y ∂law)^2 =
    variance f law / (∫ y, f y ∂law)^2 / m by field_simp] at ht
  refine (measure_mono ?_).trans ht
  intro ω hw
  change (∑ i ∈ range m, X i ω) ≤ 0 at hw
  change m * (∫ y, f y ∂law) ≤ |(∑ i ∈ range m, X i ω) - m * (∫ y, f y ∂law)|
  apply le_trans _ (neg_le_abs _)
  linarith

omit [Fintype E] [Nonempty E] in
theorem Proofs.sampling_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (law : Measure (E → ℝ)) (data : ℕ → Ω → E → ℝ) (hm : ∀ i, MeasurePreserving (data i) μ law)
    (hind : Pairwise fun i j => IndepFun (data i) (data j) μ)
    {G : Fan E} {z : E → ℝ} {r : ℝ} {H : Finset ((E → ℝ) → ℝ)}
    (hh : ∀ f ∈ H, scoreTest law f) (hs : separates G z r H) {m : ℕ} (hpos : 0 < m) :
    μ (failure G z r data m) ≤ ENNReal.ofReal (risk law H / m) := by
  let U := fun f : (E → ℝ) → ℝ => {ω | (∑ i ∈ range m, f (data i ω)) ≤ 0}
  have h : failure G z r data m ⊆ ⋃ f ∈ H, U f := by
    rintro ω ⟨v,hv,hr,hv',h⟩
    by_contra hn
    have hp : ∀ f ∈ H, 0 < ∑ i ∈ range m, f (data i ω) := by
      intro f hf
      by_contra! ht
      exact hn (Set.mem_iUnion.mpr ⟨f,Set.mem_iUnion.mpr ⟨hf,ht⟩⟩)
    exact h.not_gt (hs (fun i => data i ω) m hp v hv hr hv')
  apply (measure_mono h).trans
  apply (measure_biUnion_finset_le H U).trans
  rw [risk,sum_div,ENNReal.ofReal_sum_of_nonneg (fun i _ =>
    div_nonneg (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) (Nat.cast_nonneg _))]
  exact sum_le_sum fun i hi => lower_tail μ law data hm hind (hh i hi) hpos


end StarStickinessDraft

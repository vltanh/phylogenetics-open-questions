module
public import RelativeBlocks.Limit

@[expose] public noncomputable section

open scoped BigOperators Topology
open RelativeBlocks Finset MeasureTheory ProbabilityTheory Filter

namespace RelativeBlocksProof

lemma integrable_pow4 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : MemLp X 4 μ) (p : ℕ) (hp : p ≤ 4) :
    Integrable (fun w => X w ^ p) μ := by
  have hh : MemLp X (p:ENNReal) μ := hX.mono_exponent (by exact_mod_cast hp)
  refine hh.integrable_norm_pow'.mono' (hX.aestronglyMeasurable.pow _) ?_
  exact ae_of_all μ fun w => by simp only [norm_pow,le_rfl]

lemma squareLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : MemLp X 4 μ) : MemLp (fun w => X w ^ 2) 2 μ := by
  refine (memLp_two_iff_integrable_sq (hX.aestronglyMeasurable.pow _)).mpr ?_
  simpa only [Pi.pow_apply,← pow_mul] using integrable_pow4 hX 4 le_rfl

lemma independent_mixed {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (hX : MemLp X 4 μ) (hY : MemLp Y 4 μ) (hi : IndepFun X Y μ)
    (p q : ℕ) (hp : p ≤ 4) (hq : q ≤ 4) :
    Integrable (fun w => X w ^ p * Y w ^ q) μ ∧
      (∫ w, X w ^ p * Y w ^ q ∂μ) = (∫ w, X w ^ p ∂μ) * ∫ w, Y w ^ q ∂μ := by
  have h : IndepFun (fun w => X w ^ p) (fun w => Y w ^ q) μ :=
    hi.comp (φ := fun a => a ^ p) (ψ := fun a => a ^ q) (by fun_prop) (by fun_prop)
  have hx := integrable_pow4 hX p hp
  have hy := integrable_pow4 hY q hq
  exact ⟨h.integrable_mul hx hy,
    h.integral_mul_eq_mul_integral hx.aestronglyMeasurable hy.aestronglyMeasurable⟩

lemma sum_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (hX : MemLp X 4 μ) (hY : MemLp Y 4 μ) (hi : IndepFun X Y μ)
    (hx : (∫ w, X w ∂μ) = 0) (hy : (∫ w, Y w ∂μ) = 0) :
    (∫ w, (X w + Y w) ^ 2 ∂μ) = (∫ w, X w ^ 2 ∂μ) + ∫ w, Y w ^ 2 ∂μ ∧
    (∫ w, (X w + Y w) ^ 4 ∂μ) = (∫ w, X w ^ 4 ∂μ) + (∫ w, Y w ^ 4 ∂μ) +
      6 * ((∫ w, X w ^ 2 ∂μ) * ∫ w, Y w ^ 2 ∂μ) := by
  have hx2 := integrable_pow4 hX 2 (by decide)
  have hy2 := integrable_pow4 hY 2 (by decide)
  obtain ⟨h11,e11⟩ := independent_mixed hX hY hi 1 1 (by decide) (by decide)
  obtain ⟨h31,e31⟩ := independent_mixed hX hY hi 3 1 (by decide) (by decide)
  obtain ⟨h13,e13⟩ := independent_mixed hX hY hi 1 3 (by decide) (by decide)
  obtain ⟨h22,e22⟩ := independent_mixed hX hY hi 2 2 (by decide) (by decide)
  constructor
  · have h (w) : (X w + Y w) ^ 2 = X w ^ 2 + Y w ^ 2 + 2 * (X w ^ 1 * Y w ^ 1) := by ring
    simp_rw [h]
    rw [integral_add (hx2.fun_add hy2) (h11.const_mul 2),integral_add hx2 hy2, integral_const_mul,e11]
    simp [hx,hy]
  · have h (w) : (X w + Y w) ^ 4 = X w ^ 4 + Y w ^ 4 +
          6 * (X w ^ 2 * Y w ^ 2) + 4 * (X w ^ 3 * Y w ^ 1 + X w ^ 1 * Y w ^ 3) := by ring
    have h4 := (integrable_pow4 hX 4 le_rfl).fun_add (integrable_pow4 hY 4 le_rfl)
    simp_rw [h]
    rw [integral_add (h4.fun_add (h22.const_mul 6)) ((h31.fun_add h13).const_mul 4),
      integral_add h4 (h22.const_mul 6),integral_add (integrable_pow4 hX 4 le_rfl)
        (integrable_pow4 hY 4 le_rfl),integral_const_mul,integral_const_mul,
        integral_add h31 h13,e22,e31,e13]
    simp [hx,hy]

end RelativeBlocksProof

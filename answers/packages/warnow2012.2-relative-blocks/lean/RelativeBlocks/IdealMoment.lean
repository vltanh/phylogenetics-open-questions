module
public import RelativeBlocks.EnergyDefs
public import RelativeBlocks.Moment

@[expose] public noncomputable section

open scoped BigOperators Topology
open RelativeBlocks Finset MeasureTheory ProbabilityTheory Filter

namespace RelativeBlocksProof

lemma family_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {v F : ℝ} (h : families μ X v F) (s : Finset ℕ) :
    (∫ w, (∑ i ∈ s, X i w) ∂μ) = 0 ∧
    (∫ w, (∑ i ∈ s, X i w) ^ 2 ∂μ) = (s.card:ℝ)*v ∧
    (∫ w, (∑ i ∈ s, X i w) ^ 4 ∂μ) ≤
      (s.card:ℝ)*F + 3*s.card*((s.card:ℝ)-1)*v^2 := by
  obtain ⟨hi,hl,hc,hs,hf⟩ := h
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hni ih =>
    let Z := fun w => ∑ j ∈ s, X j w
    have hz : MemLp Z 4 μ := memLp_finsetSum _ fun j _ => hl j
    have hu : IndepFun (X i) Z μ := by
      have h := hi.indepFun_finsetSum_of_notMem₀
        (fun j => (hl j).aestronglyMeasurable.aemeasurable) hni
      have he : (∑ j ∈ s, X j) = Z := by ext; simp [Z]
      rw [he] at h
      exact h.symm
    obtain ⟨h1,h2,h4⟩ := ih
    obtain ⟨m2,m4⟩ := sum_moments (hl i) hz hu (hc i) h1
    unfold Z at m2 m4
    simp only [sum_insert hni,card_insert_of_notMem hni,Nat.cast_add,Nat.cast_one]
    refine ⟨?_, ?_, ?_⟩
    · rw [integral_add ((hl i).integrable (by norm_num))
        (integrable_finsetSum _ fun j _ => (hl j).integrable (by norm_num)), hc i, h1,add_zero]
    · rw [m2,hs,h2]; ring
    · rw [m4,hs,h2]
      linarith only [hf i,h4]

lemma family_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {v F : ℝ} (h : families μ X v F) : 0 ≤ F := by
  refine (integral_nonneg ?_).trans (h.2.2.2.2 0)
  intro w
  exact (show Even 4 by decide).pow_nonneg _

lemma fourth_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {v F : ℝ} (h : families μ X v F) (s : Finset ℕ) :
    (∫ w, (∑ i ∈ s, X i w) ^ 4 ∂μ) ≤ (F + 3*v^2) * (s.card:ℝ)^2 := by
  refine (family_moments h s).2.2.trans ?_
  have hh : (s.card:ℝ) ≤ (s.card:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) _
  nlinarith [mul_le_mul_of_nonneg_right hh (family_nonneg h),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) s.card) (sq_nonneg v)]

end RelativeBlocksProof

module

public import LocusQuartets.SpeciesBirthTime

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Species

open MeasureTheory
open scoped NNReal ENNReal

/-- A possibly unnormalized mixture of first-proposal histories, before
the independent ordinary population clock is applied. -/
def Mixture (agg : Bool) (w : ℝ) (r : (ℝ → ℝ) → ℝ) : Prop :=
  ∃ (μ : Measure ℝ) (_ : IsFiniteMeasure μ) (q : ℝ → Quiet), μ.real Set.univ = w ∧
    ∀ F, Integrable (fun x => (q x).run agg F) μ ∧ r F = ∫ x, (q x).run agg F ∂μ

namespace Mixture

variable {agg : Bool} {w v : ℝ} {r s : (ℝ → ℝ) → ℝ}

theorem congr (h : Mixture agg w r) (he : ∀ F, r F = s F) : Mixture agg w s :=
  funext he ▸ h

theorem point (q : Quiet) (agg : Bool) : Mixture agg 1 (q.run agg) := by
  refine ⟨Measure.dirac 0,inferInstance,fun _ => q,by simp,fun F => ?_⟩
  exact ⟨integrable_const _,by simp⟩

theorem zero (agg : Bool) : Mixture agg 0 (fun _ => 0) :=
  ⟨0,inferInstance,fun _ => .ordinary Mother.erasedMenu,by simp,fun _ => by simp⟩

theorem scale (h : Mixture agg w r) {c : ℝ} (hc : 0 ≤ c) :
    Mixture agg (c*w) (fun F => c*r F) := by
  obtain ⟨μ,_,q,hm,hq⟩ := h
  refine ⟨ENNReal.ofReal c • μ,⟨by simp only [smul_apply,smul_eq_mul]; finiteness⟩,q,?_,fun F => ?_⟩
  · simp [Measure.real,ENNReal.toReal_mul,ENNReal.toReal_ofReal hc,← hm]
  · refine ⟨(hq F).1.smul_measure ENNReal.ofReal_ne_top,?_⟩
    rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal hc]
    exact congrArg (fun x => c*x) (hq F).2

/-- Label the component in a disjoint measurable coordinate. The law of
all tests is preserved under this encoding. -/
theorem add (a : Mixture agg w r) (b : Mixture agg v s) :
    Mixture agg (w+v) (fun F => r F + s F) := by
  obtain ⟨μ,_,q,hm,hq⟩ := a
  obtain ⟨ν,_,p,hn,hp⟩ := b
  obtain ⟨e,he⟩ := exists_measurableEmbedding_real (ℝ × ℝ)
  let i (x : ℝ) := e (0,x)
  let j (x : ℝ) := e (1,x)
  have hi : MeasurableEmbedding i := he.comp (MeasurableEmbedding.prodMk_left _ .id)
  have hj : MeasurableEmbedding j := he.comp (MeasurableEmbedding.prodMk_left _ .id)
  let g (z : ℝ) := let y := Function.invFun e z
                   if y.1 = 0 then q y.2 else p y.2
  have gi (x : ℝ) : g (i x) = q x := by simp [g,i,Function.leftInverse_invFun he.injective _]
  have gj (x : ℝ) : g (j x) = p x := by simp [g,j,Function.leftInverse_invFun he.injective _]
  refine ⟨μ.map i + ν.map j,inferInstance,g,?_,fun F => ?_⟩
  · rw [measureReal_add_apply,← hm,← hn]
    simp [Measure.real,Measure.map_apply hi.measurable,Measure.map_apply hj.measurable]
  · have hl : Integrable (fun z => (g z).run agg F) (μ.map i) := by
      rw [hi.integrable_map_iff]
      simpa only [Function.comp_def,gi] using (hq F).1
    have hr : Integrable (fun z => (g z).run agg F) (ν.map j) := by
      rw [hj.integrable_map_iff]
      simpa only [Function.comp_def,gj] using (hp F).1
    refine ⟨hl.add_measure hr,?_⟩
    rw [integral_add_measure hl hr,hi.integral_map,hj.integral_map]
    simp only [gi,gj,(hq F).2,(hp F).2]

theorem sum {ι : Type*} (I : Finset ι) {g : ι → ℝ} {f : ι → (ℝ → ℝ) → ℝ}
    (h : ∀ i, Mixture agg (g i) (f i)) :
    Mixture agg (∑ i ∈ I, g i) (fun F => ∑ i ∈ I, f i F) := by
  induction I using Finset.cons_induction with
  | empty => simpa using zero agg
  | cons i I hi ih =>
    simp only [Finset.sum_cons]
    exact (h i).add ih

theorem weighted {μ : Measure ℝ} [IsFiniteMeasure μ] {g : ℝ → ℝ}
    (hg : Measurable g) (hu : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (q : ℝ → Quiet) (hi : ∀ F, Integrable (fun x => (q x).run agg F) μ) :
    Mixture agg (∫ x, g x ∂μ) (fun F => ∫ x, g x * (q x).run agg F ∂μ) := by
  have hb : ∀ᵐ x ∂μ, ‖g x‖ ≤ 1 := Filter.Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (hu x).1]
    exact (hu x).2
  have h₁ := Integrable.of_bound (μ := μ) hg.aestronglyMeasurable 1 hb
  have h₂ : Measurable (fun x => (g x).toNNReal) := hg.real_toNNReal
  refine ⟨μ.withDensity (fun x => ENNReal.ofReal (g x)),
    isFiniteMeasure_withDensity_ofReal h₁.hasFiniteIntegral,q,?_,fun F => ?_⟩
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun x => (hu x).1))
      hg.aestronglyMeasurable,Measure.real,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
  · constructor
    · apply (integrable_withDensity_iff_integrable_coe_smul h₂).mpr
      simpa only [Real.coe_toNNReal _ (hu _).1,smul_eq_mul] using
        (hi F).bdd_mul hg.aestronglyMeasurable hb
    · symm
      exact (integral_withDensity_eq_integral_smul (μ := μ) h₂ _).trans
        (by simp only [NNReal.smul_def,smul_eq_mul,Real.coe_toNNReal _ (hu _).1])

theorem finite_kernel {ι : Type*} [Fintype ι] (μ : Measure ℝ) [IsFiniteMeasure μ]
    (g : ι → ℝ → ℝ) (q : ι → ℝ → Quiet) (hg : ∀ i, Measurable (g i))
    (hn : ∀ i x, 0 ≤ g i x) (hw : ∀ x, ∑ i, g i x = 1)
    (hi : ∀ i F, Integrable (fun x => (q i x).run agg F) μ) :
    Mixture agg (μ.real Set.univ)
      (fun F => ∫ x, ∑ i, g i x * (q i x).run agg F ∂μ) := by
  have hu (i : ι) (x : ℝ) : 0 ≤ g i x ∧ g i x ≤ 1 :=
    ⟨hn i x,(Finset.single_le_sum (fun j _ => hn j x) (Finset.mem_univ i)).trans_eq (hw x)⟩
  have hb (i : ι) : ∀ᵐ x ∂μ, ‖g i x‖ ≤ 1 := Filter.Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (hn i x)]
    exact (hu i x).2
  have h := sum Finset.univ (fun i => weighted (μ := μ) (hg i) (hu i) (q i) (hi i))
  have he : (∑ i, ∫ x, g i x ∂μ) = μ.real Set.univ := by
    rw [← integral_finsetSum Finset.univ (f := g) (fun i _ =>
      Integrable.of_bound (hg i).aestronglyMeasurable 1 (hb i))]
    simp only [hw, integral_const,smul_eq_mul,mul_one]
  rw [he] at h
  apply h.congr
  intro F
  exact (integral_finsetSum _ (f := fun i x => g i x * (q i x).run agg F)
    (fun i _ => (hi i F).bdd_mul (hg i).aestronglyMeasurable (hb i))).symm

end Mixture
end LocusQuartets.Species

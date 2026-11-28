import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The projection step of the scalar-constraint incidence bound.
Split observation coordinates as E × F, with dim E the parameter dimension and F nontrivial.
The paper constructs the chart cover by the implicit function theorem on root-order strata. -/
open MeasureTheory Set
namespace PairwiseRates
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F]
    [MeasurableSpace (E × F)] [BorelSpace (E × F)]

/-- A differentiable lower-dimensional chart has zero ambient Lebesgue (Haar) measure. -/
theorem chart_null (μ : Measure (E × F)) [μ.IsAddHaarMeasure]
    (s : Set E) (f : E → E × F) (hf : DifferentiableOn ℝ f s) : μ (f '' s) = 0 := by
  let plane := LinearMap.ker (LinearMap.snd ℝ E F)
  have hproper : plane ≠ ⊤ := by
    obtain ⟨y, hy⟩ := exists_ne (0 : F)
    intro h
    have hmem : ((0 : E), y) ∈ plane := by rw [h]; exact Submodule.mem_top
    exact hy hmem
  let S := s ×ˢ ({0} : Set F)
  have hnull : μ S = 0 := measure_mono_null (t := (plane : Set (E × F)))
    (fun x hx => (show x.2 = 0 from hx.2)) (Measure.addHaar_submodule μ plane hproper)
  have hd : DifferentiableOn ℝ (fun z : E × F => f z.1) S :=
    hf.comp differentiable_fst.differentiableOn (fun _ hx => hx.1)
  apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ hd hnull)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨(x, 0), ⟨hx, rfl⟩, rfl⟩

/-- Countably many multiplicity charts cover only a null set of observations. -/
theorem incidence_projection_null {ι : Type*} [Countable ι]
    (μ : Measure (E × F)) [μ.IsAddHaarMeasure] (bad : Set (E × F))
    (domain : ι → Set E) (chart : ι → E → E × F)
    (smooth : ∀ i, DifferentiableOn ℝ (chart i) (domain i))
    (cover : bad ⊆ ⋃ i, chart i '' domain i) : μ bad = 0 := by
  exact measure_mono_null cover (measure_iUnion_null fun i =>
    chart_null μ (domain i) (chart i) (smooth i))
/-- Local charts on an arbitrary incidence stratum suffice. Second countability
extracts a countable cover even when the stratum is not closed. -/
theorem local_incidence_null {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    (μ : Measure (E × F)) [μ.IsAddHaarMeasure] (Z : Set X) (obs : X → E × F)
    (hloc : ∀ z : Z, ∃ (U : Set X) (s : Set E) (f : E → E × F),
      IsOpen U ∧ (z : X) ∈ U ∧ DifferentiableOn ℝ f s ∧ obs '' (Z ∩ U) ⊆ f '' s) :
    μ (obs '' Z) = 0 := by
  classical
  choose U s f hu hm hf hc using hloc
  have hcov : Z ⊆ ⋃ z : Z, U z := fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hm ⟨x, hx⟩⟩
  obtain ⟨J, hcount, hJ⟩ :=
    (HereditarilyLindelof_LindelofSets Z).elim_countable_subcover U hu hcov
  letI : Countable J := hcount.to_subtype
  apply incidence_projection_null (ι := J) μ (obs '' Z) (fun j => s j.val)
    (fun j => f j.val) (fun j => hf j.val)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨j, hj, hxu⟩ : ∃ j ∈ J, x ∈ U j := by simpa using hJ hx
  exact Set.mem_iUnion.mpr ⟨⟨j, hj⟩, hc j ⟨x, ⟨hx, hxu⟩, rfl⟩⟩

/-- A regular root-order stratum projects to a null set. Here g maps a parameter
and an observation vector to the parameter and its regularized residuals. The
invertible derivative is only required on the stratum. -/
theorem regular_incidence_null
    (μ : Measure (E × F)) [μ.IsAddHaarMeasure] (Z : Set (E × (E × F)))
    (g : E × (E × F) → E × (E × F))
    (zeros : ∀ z ∈ Z, g z = (z.1, 0))
    (regular : ∀ z ∈ Z, ∃ A : (E × (E × F)) ≃L[ℝ] (E × (E × F)),
      HasStrictFDerivAt g (A : (E × (E × F)) →L[ℝ] (E × (E × F))) z) :
    μ (Prod.snd '' Z) = 0 := by
  apply local_incidence_null μ Z Prod.snd
  intro z
  obtain ⟨A, hA⟩ := regular z z.property
  let e := hA.toPartialHomeomorph g
  let S := Z ∩ e.source
  let chart := fun p : E => (e.symm (p, 0)).2
  have hval (x : E × (E × F)) (hx : x ∈ S) : e.symm (x.1, 0) = x := by
    rw [← zeros x hx.1]
    exact e.left_inv hx.2
  refine ⟨e.source, Prod.fst '' S, chart, e.open_source, hA.mem_toPartialHomeomorph_source, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨B, hB⟩ := regular x hx.1
    have htar : (x.1, (0 : E × F)) ∈ e.target := by
      rw [← zeros x hx.1]
      exact e.map_source hx.2
    have hB' : HasStrictFDerivAt (e : (E × (E × F)) → (E × (E × F)))
        (B : (E × (E × F)) →L[ℝ] (E × (E × F))) (e.symm (x.1, 0)) := by
      rw [hval x hx]
      exact hB
    have hinv := (e.hasStrictFDerivAt_symm htar hB').hasFDerivAt.differentiableAt
    have hpad : DifferentiableAt ℝ (fun p : E => (p, (0 : E × F))) x.1 :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    exact (differentiableAt_snd.comp x.1 (hinv.comp x.1 hpad)).differentiableWithinAt
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x.1, ⟨x, hx, rfl⟩, congrArg Prod.snd (hval x hx)⟩

end PairwiseRates

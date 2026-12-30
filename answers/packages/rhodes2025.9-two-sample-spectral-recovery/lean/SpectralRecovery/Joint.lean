module

public import SpectralRecovery.Axes
public import SpectralRecovery.TripleData

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery.Marked
noncomputable section
open scoped Classical

open MeasureTheory Sequence

variable {ι Ω Ψ : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ψ]

omit [Fintype ι] in
theorem integrable_test (μ : Measure Ω) [IsFiniteMeasure μ] (X : ι → Contrast Ω)
    (s J : Finset ι) (q : ι → ℝ) (k : ι → ℕ) :
    Integrable (fun w => ∏ i ∈ J, partialTest s X q k w i) μ := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
      simp only [Finset.prod_insert hi]
      by_cases h : i ∈ s
      · simpa only [partialTest,ite_eq_left h] using integrable_below (X i) ih (q i)
      simpa only [partialTest,ite_eq_right h] using integrable_contrast_power (X i) ih (k i)

theorem product_test (X : ι → Contrast Ω) (s : Finset ι)
    (q : ι → ℝ) (k : ι → ℕ) (i : ι) (_h : i ∉ s) (w : Ω) :
    (∏ j, partialTest (insert i s) X q k w j) =
      below (q i) ((X i).z w) * ∏ j ∈ Finset.univ.erase i, partialTest s X q k w j := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp [partialTest]
  refine Finset.prod_congr rfl (fun j hj => ?_)
  simp [partialTest, (Finset.mem_erase.mp hj).1]

theorem power_test (X : ι → Contrast Ω) (s : Finset ι)
    (q : ι → ℝ) (k : ι → ℕ) (i : ι) (h : i ∉ s) (n : ℕ) (w : Ω) :
    (∏ j, partialTest s X q (Function.update k i n) w j) =
      (X i).z w^n * ∏ j ∈ Finset.univ.erase i, partialTest s X q k w j := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp [partialTest,h]
  refine Finset.prod_congr rfl (fun j hj => ?_)
  simp [partialTest, (Finset.mem_erase.mp hj).1]

theorem scores_orthant
    (μ : Measure Ω) (ν : Measure Ψ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (X : ι → Contrast Ω) (Y : ι → Contrast Ψ)
    (he : scores μ X = scores ν Y) (q : ι → ℝ) :
    orthant μ X q = orthant ν Y q := by
  have main (s : Finset ι) (k : ι → ℕ) :
      (∫ w, ∏ i, partialTest s X q k w i ∂μ) = ∫ w, ∏ i, partialTest s Y q k w i ∂ν := by
    induction s using Finset.induction_on generalizing k with
    | empty =>
        simpa [partialTest,scores,linked_score_moment]
          using congrFun he k
    | @insert i s hi ih =>
        simp_rw [product_test _ _ _ _ _ hi]
        apply weighted_below (X i) (Y i)
          (integrable_test μ X s (Finset.univ.erase i) q k)
          (integrable_test ν Y s (Finset.univ.erase i) q k)
        intro n
        simpa only [power_test _ _ _ _ _ hi] using ih (Function.update k i n)
  simpa [orthant,partialTest] using main Finset.univ 0

theorem orthant_box (μ : Measure Ω) (X : ι → Contrast Ω) (q : ι → ℝ) :
    orthant μ X q = (μ.map (fun w i => (X i).z w)).real
      (Set.univ.pi (fun i => Set.Iio (q i))) := by
  let Y : Ω → ι → ℝ := fun w i => (X i).z w
  let B := Set.univ.pi (fun i => Set.Iio (q i))
  have hy : Measurable Y := Measurable.of_eval (fun i => (X i).measurable)
  have hb : MeasurableSet B := MeasurableSet.univ_pi (fun _ => measurableSet_Iio)
  have eq : (fun w => ∏ i, below (q i) ((X i).z w)) =
      (Y ⁻¹' B).indicator (1 : Ω → ℝ) := by
    funext w
    by_cases hw : w ∈ Y ⁻¹' B
    · rw [Set.indicator_of_mem hw]
      exact Finset.prod_eq_one (fun i _ => ite_eq_left (Set.mem_univ_pi.mp hw i))
    rw [Set.indicator_of_notMem hw]
    have hn : ¬ ∀ i, (X i).z w < q i := fun h => hw (Set.mem_univ_pi.mpr h)
    obtain ⟨i, hi⟩ := not_forall.mp hn
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  rw [orthant,eq,integral_indicator_one (hy hb),Measure.real,Measure.real,Measure.map_apply hy hb]

/-- `thm:joint` Mixed scores determine the whole joint distribution of the clock contrasts. -/
theorem scores_iff_law
    (μ : Measure Ω) (ν : Measure Ψ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (X : ι → Contrast Ω) (Y : ι → Contrast Ψ) :
    scores μ X = scores ν Y ↔
      μ.map (fun w i => (X i).z w) = ν.map (fun w i => (Y i).z w) := by
  have hx : Measurable (fun w i => (X i).z w) := Measurable.of_eval (fun i => (X i).measurable)
  have hy : Measurable (fun w i => (Y i).z w) := Measurable.of_eval (fun i => (Y i).measurable)
  constructor
  · intro he
    let C : ι → Set (Set ℝ) := fun _ => Set.range Set.Iio
    have spanning (i : ι) : IsCountablySpanning (C i) := by
      refine ⟨fun n : ℕ => Set.Iio (n:ℝ),fun n => ⟨n,rfl⟩,?_⟩
      ext x
      exact ⟨fun _ => Set.mem_univ _,fun _ => Set.mem_iUnion.mpr (exists_nat_gt x)⟩
    have gen (i : ι) : MeasurableSpace.generateFrom (C i) = (inferInstance : MeasurableSpace ℝ) :=
      (borel_eq_generateFrom_Iio ℝ).symm.trans BorelSpace.measurable_eq.symm
    refine ext_of_generate_finite _ (generateFrom_eq_pi gen spanning).symm
      (IsPiSystem.pi (fun _ => isPiSystem_Iio)) ?_ ?_
    · rintro _ ⟨t,ht,rfl⟩
      rw [Set.mem_univ_pi] at ht
      choose q hq using ht
      rw [← funext hq]
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
        ((orthant_box μ X q).symm.trans ((scores_orthant μ ν X Y he q).trans (orthant_box ν Y q)))
    rw [Measure.map_apply hx MeasurableSet.univ,Measure.map_apply hy MeasurableSet.univ,
      Set.preimage_univ,Set.preimage_univ]
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    simpa [scores,linked_score_moment,Measure.real] using congrFun he 0
  intro he
  funext k
  have hx' : Continuous (fun x : ι → ℝ => ∏ i, x i ^ k i) := by fun_prop
  have a := integral_map (μ := μ) hx.aemeasurable hx'.aestronglyMeasurable
  have b := integral_map (μ := ν) hy.aemeasurable hx'.aestronglyMeasurable
  rw [he] at a
  simpa only [scores,linked_score_moment] using a.symm.trans b

/-- `thm:joint` For histories with bounded endpoint and rate sets, one grid of disjoint-site scores gives an exact equivalence test for the joint law. -/
theorem joint_identification
    (μ : Measure Ω) (ν : Measure Ψ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (X : ι → Contrast Ω) (Y : ι → Contrast Ψ) (A H : ℕ)
    (hx : Histories A H (scores μ X)) (hy : Histories A H (scores ν Y)) :
    (∀ k, (∀ i, k i < (2*A)*(2*H)) → scores μ X k = scores ν Y k) ↔
      μ.map (fun w i => (X i).z w) = ν.map (fun w i => (Y i).z w) := by
  rw [← scores_iff_law]
  exact ⟨grid_identification _ _ _ _ hx hy,fun h k _ => congrFun h k⟩

end
end SpectralRecovery.Marked

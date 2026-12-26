module
public import AlignmentMargins.Site

@[expose] public section

open AlignmentMargins Finset Filter
namespace AlignmentMarginsProof

open ProbabilityTheory MeasureTheory

noncomputable def sitePMF {n q : ℕ} (hq : 2 ≤ q) (M : Model n) : PMF (Fin n → Fin q) :=
  PMF.ofFintype (fun x => ENNReal.ofReal (siteMass M x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => model_nonneg hq M x), model_mass hq]
    simp)

lemma site_atom {n q : ℕ} (hq : 2 ≤ q) (M : Model n) (x : Fin n → Fin q) :
    (sitePMF hq M).toMeasure {x} = ENNReal.ofReal (siteMass M x) := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rfl

lemma site_integral {n q : ℕ} (hq : 2 ≤ q) (M : Model n) (f : (Fin n → Fin q) → ℝ) :
    ∫ x, f x ∂(sitePMF hq M).toMeasure = ∑ x, siteMass M x * f x := by
  rw [integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul,Measure.real_def,site_atom,ENNReal.toReal_ofReal (model_nonneg hq M _)]

lemma dataset_mass {n q L : ℕ} (hq : 2 ≤ q) (M : Model n) (data : Fin L → Fin n → Fin q) :
    Measure.pi (fun _ : Fin L => (sitePMF hq M).toMeasure) {data} =
      ENNReal.ofReal (∏ i, siteMass M (data i)) := by
  rw [Measure.pi_singleton, ENNReal.ofReal_prod_of_nonneg (fun i _ => model_nonneg hq M (data i))]
  simp only [site_atom]

lemma strong_finite {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure A) [IsProbabilityMeasure ν]
    (X : ℕ → Ω → A) (hX : ∀ t, MeasurePreserving (X t) μ ν)
    (hInd : ∀ i j, i ≠ j → IndepFun (X i) (X j) μ) (f : A → ℝ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ range n, f (X i ω)) / n)
      atTop (nhds (∫ x, f x ∂ν)) := by
  have hf := measurable_of_countable f
  have hint : Integrable (f ∘ X 0) μ := by
    rw [← integrable_map_measure hf.aestronglyMeasurable (hX 0).measurable.aemeasurable,
      (hX 0).map_eq]
    exact Integrable.of_finite
  have hident : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i =>
    ⟨(hX i).measurable.aemeasurable,(hX 0).measurable.aemeasurable,
      (hX i).map_eq.trans (hX 0).map_eq.symm⟩
  have hs := strong_law_ae_real (fun i => f ∘ X i) hint
    (fun i j h => (hInd i j h).comp hf hf) (fun i => (hident i).comp hf)
  rw [← (hX 0).map_eq,integral_map (hX 0).measurable.aemeasurable hf.aestronglyMeasurable]
  exact hs

lemma stream_law {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n q : ℕ} (hq : 2 ≤ q) (M : Model n)
    (stream : ℕ → Ω → Fin n → Fin q)
    (hobs : ∀ k x, MeasurableSet {ω | stream k ω = x})
    (hiid : ∀ (m : ℕ) (data : Fin m → Fin n → Fin q),
      μ {ω | ∀ i : Fin m, stream i.val ω = data i} =
        ENNReal.ofReal (∏ i : Fin m, siteMass M (data i))) :
    (∀ k, MeasurePreserving (stream k) μ (sitePMF hq M).toMeasure) ∧
    ∀ m : ℕ, iIndepFun (fun i : Fin m => stream i.val) μ := by
  let ν := (sitePMF hq M).toMeasure
  have hs : ∀ k, Measurable (stream k) := fun k =>
    measurable_to_countable (fun ω => hobs k (stream k ω))
  have hp (m : ℕ) : MeasurePreserving (fun ω (i : Fin m) => stream i.val ω)
      μ (Measure.pi (fun _ : Fin m => ν)) := by
    have hm : Measurable (fun ω (i : Fin m) => stream i.val ω) :=
      Measurable.of_eval (fun i => hs i.val)
    refine ⟨hm,Measure.ext_of_singleton (fun data => ?_)⟩
    rw [Measure.map_apply hm (measurableSet_singleton data), dataset_mass,← hiid]
    congr 1
    ext ω
    simp [funext_iff]
  have hm (k : ℕ) : MeasurePreserving (stream k) μ ν :=
    (measurePreserving_eval (fun _ : Fin (k+1) => ν) ⟨k,by omega⟩).comp (hp _)
  refine ⟨hm,fun m => ?_⟩
  rw [iIndepFun_iff_map_fun_eq_pi_map (f := fun i : Fin m => stream i.val) (μ := μ)
    (fun i => (hs i.val).aemeasurable)]
  simp_rw [fun i => (hm i).map_eq]
  exact (hp m).map_eq

end AlignmentMarginsProof

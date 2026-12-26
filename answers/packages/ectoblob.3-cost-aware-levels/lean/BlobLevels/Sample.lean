module

public import BlobLevels.SampleDefs

@[expose] public noncomputable section

open BlobLevels Finset MeasureTheory ProbabilityTheory
open scoped Classical NNReal

namespace BlobLevelsProof

lemma mean_tail {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (hm : 0 < m)
    (Y : Fin m → Ω → ℝ) (hy : ∀ i, Measurable (Y i)) (hi : iIndepFun Y μ)
    (B t z : ℝ) (hB : 0 < B) (ht : 0 ≤ t)
    (hr : ∀ i ω, Y i ω ∈ Set.Icc 0 B) (hz : ∀ i, (∫ ω, Y i ω ∂μ) = z) :
    μ.real {ω | t ≤ |z - (∑ i, Y i ω) / (m : ℝ)|} ≤
      2 * Real.exp (-2 * (m : ℝ) * (t / B)^2) := by
  have hind := hi.comp (γ := fun _ => ℝ) (fun _ x => x - z)
    (fun _ => measurable_id.sub_const _)
  have hmgf (i : Fin m) (_ : i ∈ univ) :
      HasSubgaussianMGF (fun ω => Y i ω - z) ((‖B-0‖₊/2)^2) μ := by
    have hh := hasSubgaussianMGF_of_mem_Icc (μ := μ) (hy i).aemeasurable (.of_forall (hr i))
    rw [hz] at hh
    exact hh
  have h := HasSubgaussianMGF.sum_of_iIndepFun hind (c := fun _ => (‖B-0‖₊/2)^2) hmgf
  have hp : 0 < (m : ℝ) := by positivity
  have hpos : 0 ≤ (m : ℝ) * t := mul_nonneg hp.le ht
  have he : -((m : ℝ) * t)^2 / (2 * ((∑ _ : Fin m, (‖B-0‖₊ / 2)^2 : ℝ≥0) : ℝ)) =
      -2 * (m : ℝ) * (t / B)^2 := by
    simp [Real.norm_eq_abs,abs_of_pos hB]
    field_simp
  rw [two_mul,← he]
  apply le_trans _ (add_le_add (h.measure_ge_le hpos) (h.neg.measure_ge_le hpos))
  apply le_trans _ (measureReal_union_le _ _)
  refine measureReal_mono ?_
  intro ω hω
  have hu := mul_le_mul_of_nonneg_left (show t ≤ |z - (∑ i, Y i ω) / (m : ℝ)| from hω) hp.le
  rw [abs_sub_comm,← abs_of_pos hp,← abs_mul,abs_of_pos hp,mul_sub,mul_div_cancel₀ _ hp.ne',
    show (m : ℝ) * z = ∑ _ : Fin m, z by simp,
    ← sum_sub_distrib] at hu
  exact le_abs.mp hu

lemma condition_bound {Ω Z W : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [Fintype Z]
    [MeasurableSingletonClass Z] [MeasurableSpace W] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → Z) (g : Ω → W) (hf : Measurable f) (hi : IndepFun f g μ)
    (A : Z → Set W) (ha : ∀ z, MeasurableSet (A z))
    (p : ℝ) (hp : ∀ z, μ.real (g ⁻¹' A z) ≤ p) :
    μ.real {ω | g ω ∈ A (f ω)} ≤ p := by
  have he : (∑ z : Z, μ.real (f ⁻¹' {z})) = 1 := by
    have hall : (⋃ z : Z, f ⁻¹' {z}) = Set.univ := by ext; simp
    rw [← measureReal_iUnion_fintype (f := fun z => f ⁻¹' {z}) _ (fun _ => hf (measurableSet_singleton _)),
      hall]
    · simp [measureReal_def]
    intro x y hxy
    exact Set.disjoint_left.mpr fun ω hx hy => hxy ((show f ω = x from hx).symm.trans hy)
  let bad := fun z => (f ⁻¹' {z}) ∩ (g ⁻¹' A z)
  refine (measureReal_mono (s₂ := ⋃ z, bad z) ?_ (measure_ne_top μ _)).trans
    ((measureReal_iUnion_fintype_le bad).trans ?_)
  · exact fun ω hω => Set.mem_iUnion.mpr ⟨f ω,rfl,hω⟩
  calc
    _ ≤ ∑ z : Z, μ.real (f ⁻¹' {z}) * p := by
      apply sum_le_sum
      intro z _
      unfold bad
      simp only [measureReal_def,hi.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton z)
        (ha z),ENNReal.toReal_mul]
      exact mul_le_mul_of_nonneg_left (hp z) ENNReal.toReal_nonneg
    _ = p := by rw [← sum_mul,he,one_mul]

lemma masked_error {m : ℕ} (hm : 0 < m) (S : Finset (Fin m)) (y z : Fin m → ℝ)
    (hy : ∀ i, y i ∈ Set.Icc (0:ℝ) 1) (hz : ∀ i, z i ∈ Set.Icc (0:ℝ) 1)
    (heq : ∀ i ∉ S, y i = z i) :
    |(∑ i, y i) / (m:ℝ) - (∑ i, z i) / (m:ℝ)| ≤ S.card / (m:ℝ) := by
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < (m:ℝ)),← sum_sub_distrib]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
  calc
    _ ≤ ∑ i : Fin m, if i ∈ S then (1:ℝ) else 0 := by
      apply sum_le_sum
      intro i _
      split
      · exact abs_le.mpr (by constructor <;> linarith [(hy i).1,(hy i).2,(hz i).1,(hz i).2])
      simp [heq i ‹_›]
    _ = _ := by simp

lemma proposal_bound {m : ℕ} {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    [Fintype Z] [MeasurableSingletonClass Z] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hm : 0 < m) (X : Fin m → Ω → Z) (hx : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (loss : Z → Levels → ℝ) (risk : Levels → ℝ)
    (hl : ∀ z u, loss z u ∈ Set.Icc (0:ℝ) 1)
    (hr : ∀ i u, (∫ ω, loss (X i ω) u ∂μ) = risk u)
    (q : Proposal m Z) (t : ℝ) (ht : 0 ≤ t) :
    μ.real {ω | let D := fun i => X i ω
      t + 2/(m:ℝ) ≤ |risk (q.atSample D) - empirical D loss (q.atSample D)|} ≤
      2 * Real.exp (-2 * (m:ℝ) * t^2) := by
  let S := q.rows
  let T := univ \ S
  let f := fun ω (i : S) => X i ω
  let g := fun ω (i : T) => X i ω
  let Y := fun (u : Levels) (b : T → Z) (i : Fin m) =>
    if h : i ∈ T then loss (b ⟨i,h⟩) u else risk u
  let bad := fun z : S → Z =>
    {b : T → Z | t ≤ |risk (q.read z) - (∑ i, Y (q.read z) b i) / (m:ℝ)|}
  have hind : IndepFun f g μ :=
    hi.indepFun_finset S T (disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi) hx
  have hb (u) : risk u ∈ Set.Icc (0:ℝ) 1 := by
    let i : Fin m := ⟨0,hm⟩
    rw [← hr i u]
    have hmeas : Measurable (fun ω => loss (X i ω) u) :=
      (measurable_of_finite (fun z => loss z u)).comp (hx i)
    have hint := (integrable_const (μ := μ) (1:ℝ)).mono' hmeas.aestronglyMeasurable
      (.of_forall fun ω => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hl _ _).1]
        exact (hl _ _).2)
    exact ⟨integral_nonneg (fun _ => (hl _ _).1),by
      simpa using integral_mono hint (integrable_const (μ := μ) (1:ℝ)) (fun _ => (hl _ _).2)⟩
  have hy (u b i) : Y u b i ∈ Set.Icc (0:ℝ) 1 := by
    unfold Y
    split
    · exact hl _ _
    exact hb _
  have hbad (z : S → Z) : μ.real (g ⁻¹' bad z) ≤ 2 * Real.exp (-2 * (m:ℝ) * t^2) := by
    let u := q.read z
    let L := fun i z => if i ∈ T then loss z u else risk u
    have he (ω i) : Y u (g ω) i = L i (X i ω) := by
      unfold Y L g
      split <;> simp [*]
    have hmean (i) : (∫ ω, Y u (g ω) i ∂μ) = risk u := by
      simp_rw [he]
      unfold L
      by_cases h : i ∈ T <;> simp [h,hr]
    have hmeas (i) : Measurable (fun ω => Y u (g ω) i) := by
      simp_rw [he]
      exact (measurable_of_finite (L i)).comp (hx i)
    have hi' : iIndepFun (fun i ω => Y u (g ω) i) μ := by
      simp_rw [he]
      exact hi.comp (γ := fun _ => ℝ) L (fun i => measurable_of_finite _)
    change μ.real {ω | t ≤ |risk u - (∑ i, Y u (g ω) i) / (m:ℝ)|} ≤ _
    simpa only [div_one] using mean_tail μ hm (fun i ω => Y u (g ω) i)
      hmeas hi' 1 t (risk u) one_pos ht (fun _ _ => hy _ _ _) hmean
  refine (measureReal_mono ?_ (measure_ne_top μ _)).trans
    (condition_bound μ f g (Measurable.of_eval (fun _ => hx _)) hind bad
      (fun _ => Set.Finite.measurableSet (Set.toFinite _)) _ hbad)
  intro ω hω
  let u := q.read (f ω)
  have h1 : t + 2/(m:ℝ) ≤ |risk u - (∑ i, loss (X i ω) u) / (m:ℝ)| := hω
  have h2 := masked_error hm S (Y u (g ω)) (fun i => loss (X i ω) u)
    (hy u (g ω)) (fun _ => hl _ _) (fun i hi => by
      have h : i ∈ T := mem_sdiff.mpr ⟨mem_univ _,hi⟩
      simp [Y,h,g])
  have h3 : (S.card:ℝ)/(m:ℝ) ≤ 2/(m:ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast q.size) (by positivity)
  change t ≤ |risk u - (∑ i, Y u (g ω) i) / (m:ℝ)|
  linarith [abs_sub_le (risk u) ((∑ i, Y u (g ω) i) / (m:ℝ)) ((∑ i, loss (X i ω) u) / (m:ℝ))]

end BlobLevelsProof

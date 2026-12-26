module
public import WindowPooling.Defs

@[expose] public section
namespace WindowPoolingProof
open WindowPooling Finset MeasureTheory ProbabilityTheory Filter
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma mean_upper {m : ℕ} (hm : 0 < m) {X : Fin m → Ω → ℝ}
    (hi : iIndepFun X μ) (hmeas : ∀ i, AEMeasurable (X i) μ)
    {a b t : ℝ} (hab : a < b) (ht : 0 ≤ t)
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc a b) :
    μ.real {ω | m*t ≤ ∑ i, (X i ω - ∫ z, X i z ∂μ)} ≤
      Real.exp (-2*m*t^2/(b-a)^2) := by
  let Y (i : Fin m) (ω : Ω) := X i ω - ∫ z, X i z ∂μ
  have hY : iIndepFun Y μ :=
    hi.comp (γ := fun _ => ℝ) (fun i x => x - ∫ z, X i z ∂μ) (fun _ => measurable_id.sub_const _)
  have hmgf (i : Fin m) (_ : i ∈ univ) :
      HasSubgaussianMGF (Y i) ((‖b - a‖₊ / 2) ^ 2) μ :=
    hasSubgaussianMGF_of_mem_Icc (hmeas i) (hb i)
  have he := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY
    (c := fun _ => (‖b-a‖₊/2)^2) hmgf (by positivity : 0 ≤ m*t)
  apply he.trans
  apply le_of_eq
  congr 1
  rw [NNReal.coe_sum]
  simp [Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hab)]
  have h : (0:ℝ) < m := by positivity
  field_simp

lemma mean_abs {m : ℕ} (hm : 0 < m) {X : Fin m → Ω → ℝ}
    (hi : iIndepFun X μ) (hmeas : ∀ i, AEMeasurable (X i) μ)
    {a b t : ℝ} (hab : a < b) (ht : 0 ≤ t)
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc a b) :
    μ.real {ω | m*t ≤ |∑ i, (X i ω - ∫ z, X i z ∂μ)|} ≤
      2*Real.exp (-2*m*t^2/(b-a)^2) := by
  have hp := mean_upper hm hi hmeas hab ht hb
  let Y (i : Fin m) (ω : Ω) := -X i ω
  have hy : iIndepFun Y μ :=
    hi.comp (γ := fun _ => ℝ) (fun _ x => -x) (fun _ => measurable_id.neg)
  have hyb (i : Fin m) : ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (-b) (-a) := by
    filter_upwards [hb i] with ω h
    exact ⟨neg_le_neg h.2,neg_le_neg h.1⟩
  have hn := mean_upper hm hy (fun i => (hmeas i).neg) (neg_lt_neg hab) ht hyb
  rw [show -a - -b = b-a by ring] at hn
  rw [two_mul]
  apply le_trans _ (add_le_add hp hn)
  apply le_trans _ (measureReal_union_le _ _)
  refine measureReal_mono ?_
  intro ω h
  simp only [Set.mem_ofPred_eq,Set.mem_union,Y,integral_neg,← neg_sub',sum_neg_distrib] at h ⊢
  exact le_abs.mp h

omit [IsProbabilityMeasure μ] in
lemma union_estimate {ι : Type*} [Fintype ι] (E : ι → Set Ω) (c : ℝ)
    (hh : ∀ i, μ.real (E i) ≤ c) :
    μ.real {ω | ∃ i, ω ∈ E i} ≤ Fintype.card ι*c := by
  have he : {ω | ∃ i, ω ∈ E i} = ⋃ i ∈ univ, E i := by ext; simp
  rw [he]
  apply (measureReal_biUnion_finset_le _ _).trans
  simpa using (sum_le_sum (s := univ) fun i _ => hh i)

lemma margin_tail {m : ℕ} (hm : 0 < m) {X : Fin m → Ω → ℝ} {δ : ℝ}
    (hi : iIndepFun X μ) (hmeas : ∀ i, AEMeasurable (X i) μ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (-1:ℝ) 1)
    (he : ∀ i, (∫ z, X i z ∂μ) ≤ -δ) (hd : 0 < δ) :
    μ.real {ω | 0 ≤ ∑ i, X i ω} ≤ Real.exp (-(m:ℝ)*δ^2/2) := by
  have hp := mean_upper hm hi hmeas (by norm_num : (-1:ℝ) < 1) hd.le hb
  rw [show (-2:ℝ)*m*δ^2/(1-(-1))^2 = -(m:ℝ)*δ^2/2 by ring] at hp
  apply le_trans _ hp
  refine measureReal_mono ?_
  intro ω h
  simp only [Set.mem_ofPred_eq,sum_sub_distrib] at h ⊢
  have hh := sum_le_sum (s := univ) fun i _ => he i
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  linarith

lemma two_rivals {m : ℕ} (hm : 0 < m) (X : Fin 2 → Fin m → Ω → ℝ)
    (hi : ∀ r, iIndepFun (X r) μ) (hmeas : ∀ r i, AEMeasurable (X r i) μ)
    (hb : ∀ r i, ∀ᵐ ω ∂μ, X r i ω ∈ Set.Icc (-1:ℝ) 1)
    {δ : ℝ} (he : ∀ r i, (∫ z, X r i z ∂μ) ≤ -δ) (hd : 0 < δ) :
    μ.real {ω | ∃ r, 0 ≤ ∑ i, X r i ω} ≤ 2*Real.exp (-(m:ℝ)*δ^2/2) := by
  have h := union_estimate (μ := μ) (fun r => {ω | 0 ≤ ∑ i, X r i ω}) _
    (fun r => margin_tail hm (hi r) (hmeas r) (hb r) (he r) hd)
  simpa using h

lemma site_noise {L : ℕ} (hL : 0 < L) (X : Fin 6 → Fin L → Ω → ℝ)
    (hi : ∀ r, iIndepFun (X r) μ) (hmeas : ∀ r i, AEMeasurable (X r i) μ)
    (hb : ∀ r i, ∀ᵐ ω ∂μ, X r i ω ∈ Set.Icc (0:ℝ) 1)
    {f D : ℝ} (hf : 0 < f) :
    μ.real {ω | ∃ r, L * (f * Real.exp (-(4*D/3))/4) ≤
      |∑ i, (X r i ω - ∫ z, X r i z ∂μ)|} ≤
      12 * Real.exp (-(L:ℝ) * f^2 * Real.exp (-(8*D/3))/8) := by
  let t := f * Real.exp (-(4*D/3))/4
  have ht : 0 ≤ t := by unfold t; positivity
  have he : -2 * L * t^2/(1-0)^2 = -(L:ℝ)*f^2*Real.exp (-(8*D/3))/8 := by
    rw [show -(8*D/3) = -(4*D/3)+ -(4*D/3) by ring,Real.exp_add]
    unfold t
    ring
  have h := union_estimate (μ := μ)
    (fun r => {ω | L*t ≤ |∑ i, (X r i ω - ∫ z, X r i z ∂μ)|}) _
    (fun r => mean_abs hL (hi r) (hmeas r) (by norm_num : (0:ℝ) < 1) ht (hb r))
  rw [he,Fintype.card_fin] at h
  apply h.trans
  norm_num
  exact le_of_eq (by ring)

lemma mismatch_gap {x y D : ℝ} (hxy : x ≤ y) (hy : y ≤ D) :
    (y-x)*Real.exp (-(4*D/3)) ≤
    3/4*(1-Real.exp (-(4*y/3))) - 3/4*(1-Real.exp (-(4*x/3))) := by
  have h := Real.add_one_le_exp (4*(y-x)/3)
  have h₁ := mul_le_mul_of_nonneg_left h (Real.exp_pos (-(4*y/3))).le
  rw [← Real.exp_add,show -(4*y/3)+4*(y-x)/3 = -(4*x/3) by ring] at h₁
  have h₂ : Real.exp (-(4*D/3)) ≤ Real.exp (-(4*y/3)) := Real.exp_le_exp.mpr (by linarith)
  linarith [mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hxy)]

end WindowPoolingProof

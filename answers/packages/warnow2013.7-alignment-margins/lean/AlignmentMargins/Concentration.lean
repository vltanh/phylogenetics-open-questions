module
public import AlignmentMargins.Sampling

@[expose] public section
namespace AlignmentMarginsProof
open AlignmentMargins Finset MeasureTheory ProbabilityTheory Filter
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

lemma bounded_pair_noise {m N : ℕ} (hm : 0 < m) (hN : 0 < N) {δ : ℝ}
    (hd : 0 < δ) (hd' : δ < 1) (p : ℝ) (X : Fin m → Ω → ℝ)
    (hi : iIndepFun X μ) (hmeas : ∀ i, AEMeasurable (X i) μ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ i, (∫ z, X i z ∂μ) = p) :
    μ.real {ω | Real.sqrt (Real.log (((2*N:ℕ):ℝ)/δ) / (2*m)) <
      |(∑ i, X i ω) / m - p|} ≤ δ/N := by
  let t := Real.sqrt (Real.log (((2*N:ℕ):ℝ)/δ) / (2*m))
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hm' : (0:ℝ) < m := by positivity
  have hl : 0 ≤ Real.log (((2*N:ℕ):ℝ)/δ) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hd]
    push_cast
    linarith
  have hv : -2*(m:ℝ)*t^2/(1-0)^2 = -Real.log (((2*N:ℕ):ℝ)/δ) := by
    unfold t
    rw [Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have ht := mean_abs hm hi hmeas (by norm_num : (0:ℝ) < 1) (Real.sqrt_nonneg _) hb
      (t := t)
  rw [hv,Real.exp_neg,Real.exp_log (by positivity)] at ht
  have he : (2:ℝ) * (((2*N:ℕ):ℝ)/δ)⁻¹ = δ/N := by
    push_cast
    field_simp
  rw [he] at ht
  apply le_trans _ ht
  refine measureReal_mono ?_
  intro ω h
  change t < |(∑ i, X i ω) / m - p| at h
  simp only [Set.mem_ofPred_eq,sum_sub_distrib,hp,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [div_sub' hm'.ne',abs_div,abs_of_pos hm',lt_div_iff₀ hm',mul_comm t] at h
  exact h.le

end AlignmentMarginsProof

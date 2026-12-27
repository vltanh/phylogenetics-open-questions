module
public import TransferObservations.Rates

@[expose] public section
namespace TransferObservations
open Finset MeasureTheory ProbabilityTheory Filter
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

lemma mismatch_gap {x y D : ℝ} (hxy : x ≤ y) (hy : y ≤ D) :
    (y-x)*Real.exp (-(4*D/3)) ≤
    3/4*(1-Real.exp (-(4*y/3))) - 3/4*(1-Real.exp (-(4*x/3))) := by
  have h := Real.add_one_le_exp (4*(y-x)/3)
  have h₁ := mul_le_mul_of_nonneg_left h (Real.exp_pos (-(4*y/3))).le
  rw [← Real.exp_add,show -(4*y/3)+4*(y-x)/3 = -(4*x/3) by ring] at h₁
  have h₂ : Real.exp (-(4*D/3)) ≤ Real.exp (-(4*y/3)) := Real.exp_le_exp.mpr (by linarith)
  linarith [mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hxy)]

/-- Simultaneous site noise over any finite family of comparisons. -/
theorem siteNoise {ι : Type*} [Fintype ι] {L : ℕ} (hL : 0 < L)
    (X : ι → Fin L → Ω → ℝ) (p : ι → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hi : ∀ j, iIndepFun (X j) μ) (hmeas : ∀ j i, AEMeasurable (X j i) μ)
    (hb : ∀ j i, ∀ᵐ ω ∂μ, X j i ω ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ j i, (∫ z, X j i z ∂μ) = p j) :
    μ.real {ω | ∃ j, t < |(∑ i, X j i ω) / L - p j|} ≤
      Fintype.card ι * (2 * Real.exp (-2 * L * t^2)) := by
  apply union_estimate (fun j => {ω | t < |(∑ i, X j i ω) / L - p j|})
  intro j
  have h := mean_abs hL (hi j) (hmeas j) (by norm_num : (0:ℝ) < 1) ht (hb j)
  rw [sub_zero,one_pow,div_one] at h
  refine le_trans (measureReal_mono ?_) h
  intro ω e
  simp only [Set.mem_ofPred_eq,sum_sub_distrib,he,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at e ⊢
  have hl : 0 < (L:ℝ) := by positivity
  rw [show (∑ i, X j i ω) - L*p j = L*((∑ i, X j i ω) / L - p j) by field_simp,
    abs_mul,abs_of_pos hl]
  exact mul_le_mul_of_nonneg_left e.le hl.le

/-- Theorem 3, failure includes estimates outside the logarithm's domain. -/
theorem jcNoise {ι : Type*} [Fintype ι] {L : ℕ} (hL : 0 < L)
    (X : ι → Fin L → Ω → ℝ) (p : ι → ℝ) (z ξ : ℝ) (hz : 0 < z) (hξ : 0 < ξ)
    (low : ∀ j, z ≤ 1 - (4/3) * p j)
    (hi : ∀ j, iIndepFun (X j) μ) (hmeas : ∀ j i, AEMeasurable (X j i) μ)
    (hb : ∀ j i, ∀ᵐ ω ∂μ, X j i ω ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ j i, (∫ a, X j i a ∂μ) = p j) :
    μ.real {ω | ∃ j, let v := (∑ i, X j i ω) / L; 1 - (4/3)*v ≤ 0 ∨ ξ ≤ |jcDistance v - jcDistance (p j)|} ≤
      Fintype.card ι * (2 * Real.exp (-(L:ℝ) * z^2 * (min 1 ξ)^2 / 8)) := by
  rw [show -(L:ℝ) * z^2 * (min 1 ξ)^2 / 8 = -2 * L * (z * min 1 ξ / 4)^2 by ring]
  refine le_trans (measureReal_mono ?_) (siteNoise hL X p _ (by positivity) hi hmeas hb he)
  rintro ω ⟨j,h⟩
  refine ⟨j,lt_of_not_ge fun e => ?_⟩
  obtain ⟨u,v⟩ := jcClose _ _ z ξ hξ hz (low j) e
  exact h.elim (not_le.mpr u) (not_le.mpr v)

/-- Theorem 5, a transfer pair with a strictly increasing distance
can hit a prescribed mismatch interval only in a short time interval. -/
theorem eventWidth (a b x y D r c t : ℝ)
    (hab : a ≤ b) (hr : 0 < r) (hxy : r * (b-a) ≤ y-x) (hy : y ≤ D)
    (hx : |3/4*(1-Real.exp (-(4*x/3))) - c| ≤ 3*t)
    (hy' : |3/4*(1-Real.exp (-(4*y/3))) - c| ≤ 3*t) :
    b-a ≤ 6*t/(r * Real.exp (-(4*D/3))) := by
  rw [le_div_iff₀ (by positivity)]
  have h := mismatch_gap (x := x) (y := y) (D := D)
    (by linarith [mul_nonneg hr.le (sub_nonneg.mpr hab)]) hy
  nlinarith [(abs_le.mp hx).1,(abs_le.mp hy').2,
    mul_le_mul_of_nonneg_right hxy (Real.exp_pos (-(4*D/3))).le]

end TransferObservations

module

public import TaxonSplits.Defs

@[expose] public noncomputable section

namespace TaxonSplitsProof

open Finset MeasureTheory ProbabilityTheory Filter
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {m d : ℕ}

lemma mean_tail (μ : Measure Ω) [IsProbabilityMeasure μ] (hm : 0 < m)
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

/-- `thm:sample` Entrywise error of an average of independent symmetric bounded measurements.
Dependence between entries of the same measurement is allowed. -/
theorem matrix_tail {Ω : Type*} [MeasurableSpace Ω] {m d : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (hm : 0 < m)
    (X : Fin m → Ω → Matrix (Fin d) (Fin d) ℝ)
    (hX : ∀ k, Measurable (X k)) (hi : iIndepFun X μ)
    (F : Matrix (Fin d) (Fin d) ℝ) (B t : ℝ) (hB : 0 < B) (ht : 0 < t)
    (hmeans : ∀ k i j, (∫ ω, X k ω i j ∂μ) = F i j)
    (hrange : ∀ k ω i j, 0 ≤ X k ω i j ∧ X k ω i j ≤ B)
    (hdiag : ∀ k ω i, X k ω i i = 0) (hs : ∀ k ω i j, X k ω i j = X k ω j i) :
    μ.real {ω | ∃ i j, t ≤ |F i j - (∑ k, X k ω i j) / (m : ℝ)|} ≤
      2 * (d.choose 2 : ℝ) * Real.exp (-2 * (m : ℝ) * (t / B)^2) := by
  let bad := fun i j => {ω | t ≤ |F i j - (∑ k, X k ω i j) / (m : ℝ)|}
  let r := 2 * Real.exp (-2 * (m : ℝ) * (t / B)^2)
  have h (i j : Fin d) : μ.real (bad i j) ≤ r := by
    exact mean_tail μ hm (fun k ω => X k ω i j)
      (fun k => Matrix.measurable_apply.comp (hX k))
      (hi.comp (γ := fun _ => ℝ) (fun _ A => A i j) (fun _ => Matrix.measurable_apply))
      B t (F i j) hB ht.le (fun k ω => hrange k ω i j) (fun k => hmeans k i j)
  let k₀ : Fin m := ⟨0,hm⟩
  have hsub : {ω | ∃ i j, ω ∈ bad i j} ⊆ ⋃ j, ⋃ i ∈ Iio j, bad i j := by
    rintro ω ⟨i,j,hij⟩
    rcases lt_trichotomy i j with hl|rfl|hl
    · exact Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion₂.mpr ⟨i,mem_Iio.mpr hl,hij⟩⟩
    · have hf : F i i = 0 := by rw [← hmeans k₀]; simp [hdiag]
      simp [bad,hdiag,hf,ht.not_ge] at hij
    have he : F j i = F i j := by
      rw [← hmeans k₀ j i,← hmeans k₀ i j]
      simp only [hs k₀ _ j i]
    refine Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion₂.mpr ⟨j,mem_Iio.mpr hl,?_⟩⟩
    simpa only [bad,Set.mem_ofPred_eq,he,hs _ ω j i] using hij
  apply (measureReal_mono hsub).trans
  apply (measureReal_iUnion_fintype_le _).trans
  refine le_trans (b := ∑ j : Fin d, (j.val : ℝ) * r) (sum_le_sum ?_) ?_
  · intro j _
    apply (measureReal_biUnion_finset_le (Iio j) (fun i => bad i j)).trans
    simpa using sum_le_card_nsmul (Iio j) (fun i => μ.real (bad i j)) r (fun i _ => h i j)
  rw [← sum_mul,← Nat.cast_sum,Fin.sum_univ_eq_sum_range (fun j => j),sum_range_id,
    ← Nat.choose_two_right]
  unfold r
  exact le_of_eq (by ring)

end TaxonSplitsProof

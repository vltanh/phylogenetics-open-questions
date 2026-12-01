module

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace BlobQueries

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

theorem subGaussian_two_sided {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} {c : ℝ≥0}
    (hY : HasSubgaussianMGF Y c μ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |Y ω|} ≤ 2 * Real.exp (-ε ^ 2 / (2 * c)) := by
  have hevent : {ω | ε ≤ |Y ω|} = {ω | ε ≤ Y ω} ∪ {ω | ε ≤ -Y ω} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_union, le_abs]
  rw [hevent]
  have hright := hY.measure_ge_le hε
  have hleft := hY.neg.measure_ge_le hε
  simp only [Pi.neg_apply] at hleft
  exact (measureReal_union_le _ _).trans (by linarith)

/-- Two-sided Hoeffding concentration for a sample mean, derived from independent
bounded observations rather than assumed as an oracle-error contract. -/
theorem bounded_average_two_sided {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : ℕ} (hM : 0 < M)
    (X : Fin M → Ω → ℝ) (p : ℝ)
    (hindep : iIndepFun X μ)
    (hmeas : ∀ i, AEMeasurable (X i) μ)
    (hbounded : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ i, (∫ ω, X i ω ∂μ) = p)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |(∑ i, X i ω) / (M : ℝ) - p|} ≤
      2 * Real.exp (-2 * (M : ℝ) * ε ^ 2) := by
  have hMreal : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMreal
  have hcenter : ∀ i, HasSubgaussianMGF (fun ω => X i ω - p) (1 / 4 : ℝ≥0) μ := by
    intro i
    have h := hasSubgaussianMGF_of_mem_Icc (hmeas i) (hbounded i)
    rw [hmean i] at h
    norm_num at h ⊢
    exact h
  have hindep_center : iIndepFun (fun i ω => X i ω - p) μ := by
    simpa [Function.comp_def] using
      hindep.comp (fun _ (x : ℝ) => x - p) (fun _ => measurable_id.sub_const p)
  have hsumG : HasSubgaussianMGF (fun ω => ∑ i : Fin M, (X i ω - p))
      (∑ _i : Fin M, (1 / 4 : ℝ≥0)) μ := by
    simpa using HasSubgaussianMGF.sum_of_iIndepFun hindep_center
      (s := Finset.univ) (c := fun _ => (1 / 4 : ℝ≥0)) (fun i _ => hcenter i)
  have htail := subGaussian_two_sided hsumG (mul_nonneg hMreal.le hε)
  have hparameter : ((∑ _i : Fin M, (1 / 4 : ℝ≥0)) : ℝ) = (M : ℝ) / 4 := by
    simp [nsmul_eq_mul, div_eq_mul_inv]
  have hexponent : -((M : ℝ) * ε) ^ 2 /
      (2 * ((∑ _i : Fin M, (1 / 4 : ℝ≥0)) : ℝ)) = -2 * (M : ℝ) * ε ^ 2 := by
    rw [hparameter]
    field_simp [hMne] <;> ring
  simp only [NNReal.coe_sum] at htail
  rw [hexponent] at htail
  have hsum : ∀ ω, (∑ i : Fin M, (X i ω - p)) =
      (M : ℝ) * ((∑ i : Fin M, X i ω) / (M : ℝ) - p) := by
    intro ω
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hMne] <;> ring
  have hevent : {ω | ε ≤ |(∑ i : Fin M, X i ω) / (M : ℝ) - p|} =
      {ω | (M : ℝ) * ε ≤ |∑ i : Fin M, (X i ω - p)|} := by
    ext ω
    simp only [Set.mem_setOf_eq, hsum, abs_mul, abs_of_pos hMreal]
    constructor <;> intro h <;> nlinarith
  rw [hevent]
  exact htail

/-- A fixed finite family may share all underlying data. Only the observations
within each estimator must be independent. -/
theorem finite_bounded_averages {Ω Q : Type} [MeasurableSpace Ω] [Fintype Q]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : ℕ} (hM : 0 < M)
    (X : Q → Fin M → Ω → ℝ) (p : Q → ℝ)
    (hindep : ∀ q, iIndepFun (X q) μ)
    (hmeas : ∀ q i, AEMeasurable (X q i) μ)
    (hbounded : ∀ q i, ∀ᵐ ω ∂μ, X q i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ q i, (∫ ω, X q i ω ∂μ) = p q)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ∃ q, ε ≤ |(∑ i, X q i ω) / (M : ℝ) - p q|} ≤
      (2 * (Fintype.card Q : ℝ)) * Real.exp (-2 * (M : ℝ) * ε ^ 2) := by
  have hevent : {ω | ∃ q, ε ≤ |(∑ i, X q i ω) / (M : ℝ) - p q|} =
      ⋃ q, {ω | ε ≤ |(∑ i, X q i ω) / (M : ℝ) - p q|} := by
    ext ω
    simp
  rw [hevent]
  calc
    _ ≤ ∑ q, μ.real {ω | ε ≤ |(∑ i, X q i ω) / (M : ℝ) - p q|} :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _q : Q, 2 * Real.exp (-2 * (M : ℝ) * ε ^ 2) := by
      apply Finset.sum_le_sum
      intro q _
      exact bounded_average_two_sided hM (X q) (p q) (hindep q)
        (hmeas q) (hbounded q) (hmean q) hε
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

/-- Simultaneous concentration of the three concordance-factor coordinates on
a fixed finite query family, including the exact-oracle reference trace. -/
theorem cf_uniform_concentration {Ω Q : Type} [MeasurableSpace Ω] [Fintype Q]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : ℕ} (hM : 0 < M)
    (X : Q → Fin 3 → Fin M → Ω → ℝ) (p : Q → Fin 3 → ℝ)
    (hindep : ∀ q j, iIndepFun (X q j) μ)
    (hmeas : ∀ q j i, AEMeasurable (X q j i) μ)
    (hbounded : ∀ q j i, ∀ᵐ ω ∂μ, X q j i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ q j i, (∫ ω, X q j i ω ∂μ) = p q j)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ∃ q j, ε ≤ |(∑ i, X q j i ω) / (M : ℝ) - p q j|} ≤
      (6 * (Fintype.card Q : ℝ)) * Real.exp (-2 * (M : ℝ) * ε ^ 2) := by
  have h := finite_bounded_averages (Q := Q × Fin 3) hM
    (fun q => X q.1 q.2) (fun q => p q.1 q.2)
    (fun q => hindep q.1 q.2) (fun q => hmeas q.1 q.2)
    (fun q => hbounded q.1 q.2) (fun q => hmean q.1 q.2) hε
  have hevent : {ω | ∃ q : Q × Fin 3,
      ε ≤ |(∑ i, X q.1 q.2 i ω) / (M : ℝ) - p q.1 q.2|} =
      {ω | ∃ q j, ε ≤ |(∑ i, X q j i ω) / (M : ℝ) - p q j|} := by
    ext ω
    simp only [Set.mem_setOf_eq, Prod.exists]
  rw [hevent] at h
  calc
    _ ≤ _ := h
    _ = _ := by
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
      ring

end BlobQueries

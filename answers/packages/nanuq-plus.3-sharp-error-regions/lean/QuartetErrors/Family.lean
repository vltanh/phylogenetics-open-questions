module

public import QuartetErrors.RepDefs

@[expose] public section

namespace QuartetErrors

open ProbabilityTheory MeasureTheory

/-- A joint bound for a family of one-sided comparisons. Each statistic has
independent summands, but different statistics can use the same data. -/
theorem simultaneous_bound {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m n : ℕ} (hn : 0 < n) (X : Fin m → Fin n → Ω → ℝ)
    (hX : ∀ j, iIndepFun (X j) μ)
    (hm : ∀ j k, AEMeasurable (X j k) μ)
    (hb : ∀ j k ω, X j k ω ∈ Set.Icc (0 : ℝ) 1)
    {r : ℝ} (hr : 0 ≤ r) :
    μ.real {ω | ∃ j, (n : ℝ) * r ≤ ∑ k, (X j k ω - ∫ y, X j k y ∂μ)} ≤
      m * Real.exp (-2 * n * r ^ 2) := by
  let E (j : Fin m) := {ω | (n : ℝ) * r ≤ ∑ k, (X j k ω - ∫ y, X j k y ∂μ)}
  have hj (j : Fin m) : μ.real (E j) ≤ Real.exp (-2 * n * r ^ 2) := by
    have hi := (hX j).comp (fun k z => z - ∫ y, X j k y ∂μ)
      (fun k => measurable_id.sub_const _)
    have hh := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      (s := Finset.univ) (c := fun _ => (‖(1 : ℝ) - 0‖₊ / 2) ^ 2)
      hi (fun k _ => hasSubgaussianMGF_of_mem_Icc (hm j k)
        (ae_of_all _ (hb j k))) (mul_nonneg (Nat.cast_nonneg n) hr)
    apply hh.trans
    apply le_of_eq
    congr 1
    have hne : (n : ℝ) ≠ 0 := by positivity
    norm_num
    field_simp
    ring
  have he : {ω | ∃ j, (n : ℝ) * r ≤ ∑ k, (X j k ω - ∫ y, X j k y ∂μ)} = ⋃ j, E j := by
    ext ω
    simp [E]
  rw [he]
  refine (measureReal_iUnion_fintype_le E).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hj j)

end QuartetErrors

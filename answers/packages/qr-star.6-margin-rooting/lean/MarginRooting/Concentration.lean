import MarginRooting.Deterministic

open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory

namespace MarginRooting

variable {Γ : Type*} [MeasurableSpace Γ]

instance (ν : Measure Γ) [IsProbabilityMeasure ν] (m : ℕ) :
    IsProbabilityMeasure (iidMeasure ν m) := by
  unfold iidMeasure
  infer_instance

/-- Hoeffding concentration proved for the actual product measure, using Mathlib's
bounded-variable lemma and independent-sum theorem. -/
theorem iid_coordinate_deviation (ν : Measure Γ) [IsProbabilityMeasure ν]
    (F : Γ → ℝ) (hF : Measurable F) (hbounded : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1)
    (m : ℕ) (hm : 0 < m) (e : ℝ) (he : 0 ≤ e) :
    (iidMeasure ν m).real {w | e ≤ |empiricalMean F m w - populationMean ν F|} ≤
      2 * Real.exp (-2 * (m : ℝ) * e ^ 2) := by
  let μ : Measure (Fin m → Γ) := iidMeasure ν m
  letI : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  let a : ℝ := populationMean ν F
  let Y : Fin m → (Fin m → Γ) → ℝ := fun j w => F (w j) - a
  let S : (Fin m → Γ) → ℝ := fun w => ∑ j : Fin m, Y j w
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsub (j : Fin m) : HasSubgaussianMGF (Y j) (1 / 4 : ℝ≥0) μ := by
    have hmeas : Measurable (fun w : Fin m → Γ => F (w j)) :=
      hF.comp (measurable_pi_apply j)
    have hmean : (∫ w : Fin m → Γ, F (w j) ∂μ) = a :=
      integral_comp_eval hF.aestronglyMeasurable
    have h := hasSubgaussianMGF_of_mem_Icc hmeas.aemeasurable
      (ae_of_all μ (fun w => hbounded (w j)))
    rw [hmean] at h
    convert h using 1 <;> norm_num
  have hindep : iIndepFun Y μ :=
    iIndepFun_pi (fun _ : Fin m => (hF.sub_const a).aemeasurable)
  have hsum : HasSubgaussianMGF S ((m : ℝ≥0) / 4) μ := by
    have h := HasSubgaussianMGF.sum_of_iIndepFun hindep
      (s := Finset.univ) (c := fun _ : Fin m => (1 / 4 : ℝ≥0)) (fun j _ => hsub j)
    simpa [S, nsmul_eq_mul, div_eq_mul_inv] using h
  have hright := hsum.measure_ge_le (show 0 ≤ (m : ℝ) * e by positivity)
  have hleft := hsum.neg.measure_ge_le (show 0 ≤ (m : ℝ) * e by positivity)
  have hexponent :
      -((m : ℝ) * e) ^ 2 / (2 * (((m : ℝ≥0) / 4 : ℝ≥0) : ℝ)) =
        -2 * (m : ℝ) * e ^ 2 := by
    push_cast
    field_simp [ne_of_gt hmR]
    <;> ring
  rw [hexponent] at hright hleft
  have hcenter (w : Fin m → Γ) :
      S w = (m : ℝ) * (empiricalMean F m w - a) := by
    simp only [S, Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    unfold empiricalMean
    field_simp [ne_of_gt hmR]
    <;> ring
  have hsubset : {w : Fin m → Γ | e ≤ |empiricalMean F m w - a|} ⊆
      {w | (m : ℝ) * e ≤ S w} ∪ {w | (m : ℝ) * e ≤ -S w} := by
    intro w hw
    change e ≤ |empiricalMean F m w - a| at hw
    change ((m : ℝ) * e ≤ S w) ∨ ((m : ℝ) * e ≤ -S w)
    rcases le_total 0 (empiricalMean F m w - a) with hpos | hneg
    · rw [abs_of_nonneg hpos] at hw
      left
      rw [hcenter]
      exact mul_le_mul_of_nonneg_left hw hmR.le
    · rw [abs_of_nonpos hneg] at hw
      right
      have hmul := mul_le_mul_of_nonneg_left hw hmR.le
      simpa only [mul_neg, ← hcenter] using hmul
  calc
    μ.real {w | e ≤ |empiricalMean F m w - a|} ≤
        μ.real ({w | (m : ℝ) * e ≤ S w} ∪ {w | (m : ℝ) * e ≤ -S w}) :=
      measureReal_mono hsubset
    _ ≤ μ.real {w | (m : ℝ) * e ≤ S w} + μ.real {w | (m : ℝ) * e ≤ -S w} :=
      measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-2 * (m : ℝ) * e ^ 2) := by
      change μ.real {w | (m : ℝ) * e ≤ -S w} ≤ _ at hleft
      linarith

/-- The coordinates share the same full observations. No between-coordinate
independence is needed for the union bound. -/
theorem iid_uniform_deviation {I : Type*} [Fintype I]
    (ν : Measure Γ) [IsProbabilityMeasure ν]
    (F : I → Γ → ℝ) (hF : ∀ i, Measurable (F i))
    (hbounded : ∀ i x, F i x ∈ Set.Icc (0 : ℝ) 1)
    (m : ℕ) (hm : 0 < m) (e : ℝ) (he : 0 ≤ e) :
    (iidMeasure ν m).real {w | ∃ i, e ≤ |empiricalMean (F i) m w - populationMean ν (F i)|} ≤
      2 * (Fintype.card I : ℝ) * Real.exp (-2 * (m : ℝ) * e ^ 2) := by
  have hset : {w : Fin m → Γ | ∃ i, e ≤ |empiricalMean (F i) m w - populationMean ν (F i)|} =
      ⋃ i : I, {w | e ≤ |empiricalMean (F i) m w - populationMean ν (F i)|} := by
    ext w
    simp
  rw [hset]
  calc
    (iidMeasure ν m).real (⋃ i : I,
        {w | e ≤ |empiricalMean (F i) m w - populationMean ν (F i)|}) ≤
        ∑ i : I, (iidMeasure ν m).real
          {w | e ≤ |empiricalMean (F i) m w - populationMean ν (F i)|} :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : I, 2 * Real.exp (-2 * (m : ℝ) * e ^ 2) :=
      Finset.sum_le_sum fun i _ => iid_coordinate_deviation ν (F i) (hF i)
        (hbounded i) m hm e he
    _ = 2 * (Fintype.card I : ℝ) * Real.exp (-2 * (m : ℝ) * e ^ 2) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

variable {E Q : Type*} [Fintype Q] [Nonempty Q]

/-- The complete product-measure error bound for the maximum-margin rooting score. -/
theorem iid_root_failure_bound (ν : Measure Γ) [IsProbabilityMeasure ν]
    (F : Q → Outcome → Γ → ℝ) (hF : ∀ q i, Measurable (F q i))
    (hbounded : ∀ q i x, F q i x ∈ Set.Icc (0 : ℝ) 1)
    (view : E → Q → Root) (hid : RootIdentifying view) (r : E)
    {g e τ : ℝ} (hp : ∀ q, Population (view r q) (populationFrequencies ν F q) g)
    (he : 0 ≤ e) (hτ₀ : 4 * e < τ) (hτg : τ ≤ g) (m : ℕ) (hm : 0 < m) :
    (iidMeasure ν m).real {w | RootFailure view r τ F m w} ≤
      30 * (Fintype.card Q : ℝ) * Real.exp (-2 * (m : ℝ) * e ^ 2) := by
  classical
  have hsubset : {w : Fin m → Γ | RootFailure view r τ F m w} ⊆
      {w | ∃ z : Q × Outcome,
        e ≤ |empiricalMean (F z.1 z.2) m w - populationMean ν (F z.1 z.2)|} := by
    intro w hw
    by_contra hsmall
    change ¬ (∃ z : Q × Outcome,
      e ≤ |empiricalMean (F z.1 z.2) m w - populationMean ν (F z.1 z.2)|) at hsmall
    have hclose : ∀ q, Close e (populationFrequencies ν F q) (empiricalFrequencies F m w q) := by
      intro q i
      exact (lt_of_not_ge (fun h => hsmall ⟨(q, i), h⟩)).le
    obtain ⟨s, hne, hscore⟩ := hw
    have hstrict := global_unique_minimum hid hne hp hclose he hτ₀ hτg
    exact (not_lt_of_ge hscore) hstrict
  have huniform := iid_uniform_deviation ν (fun z : Q × Outcome => F z.1 z.2)
    (fun z => hF z.1 z.2) (fun z => hbounded z.1 z.2) m hm e he
  have hcard : (Fintype.card (Q × Outcome) : ℝ) = 15 * (Fintype.card Q : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hh := (measureReal_mono hsubset).trans huniform
  rw [hcard] at hh
  nlinarith

end MarginRooting

import IncFnj.Main

namespace IncFnj

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

/-- Hoeffding concentration for the JC4 correlation of a single labelled pair. -/
theorem jc_mismatch_correlation_tail {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m)
    (D η : ℝ) (hη : 0 ≤ η) (X : Fin m → Ω → ℝ)
    (independent : iIndepFun X μ) (measurable : ∀ i, AEMeasurable (X i) μ)
    (bounded : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (mean : ∀ i, ∫ ω, X i ω ∂μ = 3 / 4 * (1 - JCDecay D)) :
    μ.real {ω | η ≤ |JCDecay D - estimatedCorrelation X ω|} ≤
      2 * Real.exp (-(9 : ℝ) * m * η ^ 2 / 8) := by
  let p : ℝ := 3 / 4 * (1 - JCDecay D)
  let ε : ℝ := (m : ℝ) * (3 * η / 4)
  let U : Fin m → Ω → ℝ := fun i ω => X i ω - p
  let L : Fin m → Ω → ℝ := fun i ω => -(U i ω)
  have mPos : (0 : ℝ) < m := by exact_mod_cast hm
  have eps : 0 ≤ ε := mul_nonneg mPos.le (by linarith)
  have subG (i : Fin m) : HasSubgaussianMGF (U i) (1 / 4) μ := by
    have h := hasSubgaussianMGF_of_mem_Icc (measurable i) (bounded i)
    rw [mean i] at h
    norm_num at h
    exact h
  have indU : iIndepFun U μ := independent.comp (fun _ x => x - p)
    (fun _ => measurable_id.sub_const p)
  have indL : iIndepFun L μ := indU.comp (fun _ x => -x) (fun _ => measurable_id.neg)
  have sumVar : (∑ _i : Fin m, ((1 : ℝ≥0) / 4) : ℝ≥0) = m / 4 := by
    simp [nsmul_eq_mul, div_eq_mul_inv]
  have exponent : -ε ^ 2 / (2 * ((m : ℝ) / 4)) = -(9 : ℝ) * m * η ^ 2 / 8 := by
    dsimp [ε]
    field_simp
    ring
  have upper : μ.real {ω | ε ≤ ∑ i : Fin m, U i ω} ≤
      Real.exp (-(9 : ℝ) * m * η ^ 2 / 8) := by
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (s := Finset.univ) indU
      (fun i _ => subG i) eps
    rw [sumVar] at h
    push_cast at h
    rw [exponent] at h
    exact h
  have lower : μ.real {ω | ε ≤ ∑ i : Fin m, L i ω} ≤
      Real.exp (-(9 : ℝ) * m * η ^ 2 / 8) := by
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (s := Finset.univ) indL
      (fun i _ => (subG i).neg) eps
    rw [sumVar] at h
    push_cast at h
    rw [exponent] at h
    exact h
  have cover : {ω | η ≤ |JCDecay D - estimatedCorrelation X ω|} ⊆
      {ω | ε ≤ ∑ i : Fin m, U i ω} ∪ {ω | ε ≤ ∑ i : Fin m, L i ω} := by
    intro ω error
    change η ≤ |JCDecay D - estimatedCorrelation X ω| at error
    have balance : (m : ℝ) * (JCDecay D - estimatedCorrelation X ω) = 4 / 3 * ∑ i : Fin m, U i ω := by
      dsimp only [estimatedCorrelation, U]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [p]
      field_simp
      ring
    have lowerEq : ∑ i : Fin m, L i ω = -(∑ i : Fin m, U i ω) := Finset.sum_neg_distrib (fun i => U i ω)
    rcases le_abs.mp error with error | error
    · left
      change ε ≤ ∑ i : Fin m, U i ω
      have h := mul_le_mul_of_nonneg_left error mPos.le
      dsimp [ε]
      linarith
    · right
      change ε ≤ ∑ i : Fin m, L i ω
      rw [lowerEq]
      have h := mul_le_mul_of_nonneg_left error mPos.le
      dsimp [ε]
      linarith
  calc
    _ ≤ μ.real ({ω | ε ≤ ∑ i : Fin m, U i ω} ∪ {ω | ε ≤ ∑ i : Fin m, L i ω}) := measureReal_mono cover
    _ ≤ _ := (measureReal_union_le _ _).trans (by linarith)

private theorem pair_count (n : ℕ) : Fintype.card (LeafPair n) = n.choose 2 := by
  classical
  let s : Finset (Fin n × Fin n) := (Finset.univ ×ˢ Finset.univ).filter (fun p => p.1 < p.2)
  have h : Fintype.card (LeafPair n) = s.card := Fintype.card_of_subtype s (by simp [s])
  rw [h]
  simpa [s] using (Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin n))))

/-- The displayed sample budget bounds the union of the bad JC4 pair events. -/
theorem jc_uniform_correlation_event {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n m : ℕ} (hn : 3 ≤ n) (hm : 0 < m)
    (D : LeafPair n → ℝ) (r f δ : ℝ) (hf : 0 < f) (hd0 : 0 < δ) (hd1 : δ < 1)
    (budget : JCBudget n r f δ ≤ (m : ℝ)) (X : LeafPair n → Fin m → Ω → ℝ)
    (independent : ∀ p, iIndepFun (X p) μ)
    (measurable : ∀ p i, AEMeasurable (X p i) μ)
    (bounded : ∀ p i, ∀ᵐ ω ∂μ, X p i ω ∈ Set.Icc (0 : ℝ) 1)
    (mean : ∀ p i, ∫ ω, X p i ω ∂μ = 3 / 4 * (1 - JCDecay (D p))) :
    μ.real {ω | ∃ p, JCMargin r f ≤ |JCDecay (D p) - estimatedCorrelation (X p) ω|} ≤ δ := by
  have margin : 0 ≤ JCMargin r f := mul_nonneg (Real.exp_pos _).le
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
  let bound := Real.exp (-(9 : ℝ) * m * JCMargin r f ^ 2 / 8)
  let bad : LeafPair n → Set Ω := fun p => {ω | JCMargin r f ≤ |JCDecay (D p) - estimatedCorrelation (X p) ω|}
  have union : {ω | ∃ p, JCMargin r f ≤ |JCDecay (D p) - estimatedCorrelation (X p) ω|} = ⋃ p, bad p := by
    ext ω; simp [bad]
  have count : n.choose 2 * 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd]
  have countR : (n.choose 2 : ℝ) * 2 = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast count
  rw [union]
  calc
    _ ≤ ∑ p, μ.real (bad p) := measureReal_iUnion_fintype_le bad
    _ ≤ ∑ _p : LeafPair n, 2 * bound := by
      apply Finset.sum_le_sum
      intro p _
      exact jc_mismatch_correlation_tail μ hm (D p) (JCMargin r f) margin (X p) (independent p)
        (measurable p) (bounded p) (mean p)
    _ = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * bound := by
      simp only [Finset.sum_const, Finset.card_univ, pair_count, nsmul_eq_mul, ← mul_assoc, countR]
    _ ≤ δ := jc_budget_tail n m r f δ hn hf hd0 hd1 budget

end IncFnj

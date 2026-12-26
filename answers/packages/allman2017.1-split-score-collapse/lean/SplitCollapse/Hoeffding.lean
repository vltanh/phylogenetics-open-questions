import SplitCollapse.Recovery

namespace SplitCollapse
open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory
noncomputable section

/-- Two-sided finite-sample accuracy. The assumptions are bounded independent
site observations and their means, not an assumed tail inequality. -/
theorem hoeffding_pair_accuracy {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (N : ℕ) (hN : 0 < N)
    (Y : Fin N → Ω → ℝ) (p : ℝ) (hmeas : ∀ i, Measurable (Y i))
    (hrange : ∀ i ω, Y i ω ∈ Set.Icc (0 : ℝ) 1)
    (hindep : iIndepFun Y μ) (hmean : ∀ i, (∫ ω, Y i ω ∂μ) = p) :
    μ.real {ω | (1 / 64 : ℝ) ≤ |siteAverage Y ω - p|} ≤
      2 * Real.exp (-(N : ℝ) / 2048) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNR
  have hs : ∀ i, HasSubgaussianMGF (fun ω => Y i ω - p) (1 / 4 : ℝ≥0) μ := by
    intro i
    have ht := hasSubgaussianMGF_of_mem_Icc (a := (0 : ℝ)) (b := 1)
      (hmeas i).aemeasurable (ae_of_all μ (hrange i))
    norm_num [hmean i] at ht
    exact ht
  have hi : iIndepFun (fun i ω => Y i ω - p) μ := by
    change iIndepFun (fun i => (fun x : ℝ => x - p) ∘ Y i) μ
    exact hindep.comp (fun _ => fun x : ℝ => x - p) (fun _ => by fun_prop)
  let S : Ω → ℝ := fun ω => ∑ i, (Y i ω - p)
  have hS : HasSubgaussianMGF S ((N : ℝ≥0) / 4) μ := by
    have ht := HasSubgaussianMGF.sum_of_iIndepFun hi
      (s := Finset.univ) (c := fun _ => (1 / 4 : ℝ≥0)) (fun i _ => hs i)
    simpa [S, div_eq_mul_inv] using ht
  have hexp : -((N : ℝ) / 64) ^ 2 / (2 * ((N : ℝ) / 4)) = -(N : ℝ) / 2048 := by
    field_simp [hNne] <;> ring
  have hu : μ.real {ω | (N : ℝ) / 64 ≤ S ω} ≤ Real.exp (-(N : ℝ) / 2048) := by
    have ht := hS.measure_ge_le (ε := (N : ℝ) / 64) (by positivity)
    simpa only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_ofNat, hexp] using ht
  have hl : μ.real {ω | (N : ℝ) / 64 ≤ -S ω} ≤ Real.exp (-(N : ℝ) / 2048) := by
    have ht := hS.neg.measure_ge_le (ε := (N : ℝ) / 64) (by positivity)
    simpa only [Pi.neg_apply, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_ofNat, hexp] using ht
  have hSform (ω : Ω) : S ω = (N : ℝ) * (siteAverage Y ω - p) := by
    dsimp [S, siteAverage]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hNne] <;> ring
  have hsubset : {ω | (1 / 64 : ℝ) ≤ |siteAverage Y ω - p|} ⊆
      {ω | (N : ℝ) / 64 ≤ S ω} ∪ {ω | (N : ℝ) / 64 ≤ -S ω} := by
    intro ω hω
    change (1 / 64 : ℝ) ≤ |siteAverage Y ω - p| at hω
    rcases le_abs.mp hω with h | h
    · left
      have hm := mul_le_mul_of_nonneg_left h hNR.le
      change (N : ℝ) / 64 ≤ S ω
      rw [hSform]
      nlinarith
    · right
      have hm := mul_le_mul_of_nonneg_left h hNR.le
      change (N : ℝ) / 64 ≤ -S ω
      rw [hSform]
      nlinarith
  calc
    μ.real {ω | (1 / 64 : ℝ) ≤ |siteAverage Y ω - p|} ≤
        μ.real ({ω | (N : ℝ) / 64 ≤ S ω} ∪ {ω | (N : ℝ) / 64 ≤ -S ω}) :=
      measureReal_mono hsubset (measure_ne_top μ _)
    _ ≤ μ.real {ω | (N : ℝ) / 64 ≤ S ω} +
        μ.real {ω | (N : ℝ) / 64 ≤ -S ω} := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-(N : ℝ) / 2048) := by linarith

/-- A fixed anchor recovers the central split from independent site indicators.
No independence between comparisons with different taxa is required. -/
theorem measure_central_split_failure {L Ω : Type*} [Fintype L] [DecidableEq L]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : ℕ) (hN : 0 < N) (Y : L → Fin N → Ω → ℝ)
    (label : L → Bool) (a : L) (p : L → ℝ)
    (hmeas : ∀ v i, Measurable (Y v i))
    (hrange : ∀ v i ω, Y v i ω ∈ Set.Icc (0 : ℝ) 1)
    (hindep : ∀ v, iIndepFun (Y v) μ)
    (hmean : ∀ v i, (∫ ω, Y v i ω ∂μ) = p v)
    (hwithin : ∀ v, v ≠ a → label v = label a → 31 / 96 ≤ p v)
    (hcross : ∀ v, v ≠ a → label v ≠ label a → p v ≤ 7 / 24) :
    μ.real {ω | ∃ v, ¬ (recoveredSide Y a ω v ↔ label v = label a)} ≤
      2 * ((Fintype.card L - 1 : ℕ) : ℝ) * Real.exp (-(N : ℝ) / 2048) := by
  classical
  let bad : L → Set Ω := fun v => {ω | (1 / 64 : ℝ) ≤ |siteAverage (Y v) ω - p v|}
  let s : Finset L := Finset.univ.erase a
  have hsub : {ω | ∃ v, ¬ (recoveredSide Y a ω v ↔ label v = label a)} ⊆
      ⋃ v ∈ s, bad v := by
    intro ω hω
    obtain ⟨v, hv⟩ := hω
    have hne : v ≠ a := by
      intro heq
      subst v
      exact hv (by simp [recoveredSide])
    have hbad : ω ∈ bad v := by
      change (1 / 64 : ℝ) ≤ |siteAverage (Y v) ω - p v|
      by_contra hnot
      have ht := threshold_separation (p v) (siteAverage (Y v) ω)
        (label v = label a) (hwithin v hne) (hcross v hne) (lt_of_not_ge hnot)
      exact hv (by simpa [recoveredSide, hne] using ht)
    exact Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr ⟨by simp [s, hne], hbad⟩⟩
  calc
    μ.real {ω | ∃ v, ¬ (recoveredSide Y a ω v ↔ label v = label a)} ≤
        μ.real (⋃ v ∈ s, bad v) := measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ v ∈ s, μ.real (bad v) := measureReal_biUnion_finset_le s bad
    _ ≤ ∑ _v ∈ s, 2 * Real.exp (-(N : ℝ) / 2048) := by
      apply Finset.sum_le_sum
      intro v _
      exact hoeffding_pair_accuracy μ N hN (Y v) (p v)
        (hmeas v) (hrange v) (hindep v) (hmean v)
    _ = 2 * ((Fintype.card L - 1 : ℕ) : ℝ) * Real.exp (-(N : ℝ) / 2048) := by
      simp [s, Finset.card_erase_of_mem (Finset.mem_univ a), mul_assoc, mul_comm, mul_left_comm]

theorem exponential_budget (A ε n : ℝ) (hA : 0 < A) (hε : 0 < ε)
    (hn : 2048 * Real.log (A / ε) ≤ n) :
    A * Real.exp (-n / 2048) ≤ ε := by
  have hexp : Real.exp (-n / 2048) ≤ ε / A := by
    calc
      Real.exp (-n / 2048) ≤ Real.exp (-Real.log (A / ε)) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = ε / A := by rw [Real.exp_neg, Real.exp_log (div_pos hA hε)]; simp
  calc
    A * Real.exp (-n / 2048) ≤ A * (ε / A) := mul_le_mul_of_nonneg_left hexp hA.le
    _ = ε := by field_simp [ne_of_gt hA]

theorem logarithmic_central_split_recovery {L Ω : Type*} [Fintype L] [DecidableEq L]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hL : 2 ≤ Fintype.card L) (N : ℕ) (hN : 0 < N)
    (Y : L → Fin N → Ω → ℝ) (label : L → Bool) (a : L) (p : L → ℝ)
    (hmeas : ∀ v i, Measurable (Y v i))
    (hrange : ∀ v i ω, Y v i ω ∈ Set.Icc (0 : ℝ) 1)
    (hindep : ∀ v, iIndepFun (Y v) μ)
    (hmean : ∀ v i, (∫ ω, Y v i ω ∂μ) = p v)
    (hwithin : ∀ v, v ≠ a → label v = label a → 31 / 96 ≤ p v)
    (hcross : ∀ v, v ≠ a → label v ≠ label a → p v ≤ 7 / 24)
    (ε : ℝ) (hε : 0 < ε)
    (hbudget : 2048 * Real.log (2 * ((Fintype.card L - 1 : ℕ) : ℝ) / ε) ≤ N) :
    μ.real {ω | ∃ v, ¬ (recoveredSide Y a ω v ↔ label v = label a)} ≤ ε := by
  have hA : (0 : ℝ) < 2 * ((Fintype.card L - 1 : ℕ) : ℝ) := by
    have hn : 0 < Fintype.card L - 1 := by omega
    have hnR : (0 : ℝ) < ((Fintype.card L - 1 : ℕ) : ℝ) := by exact_mod_cast hn
    positivity
  exact (measure_central_split_failure μ N hN Y label a p hmeas hrange hindep
    hmean hwithin hcross).trans (exponential_budget _ ε N hA hε hbudget)

end
end SplitCollapse

import SpiderPCA.Defs

noncomputable section
namespace SpiderPCA

/-- The elementary uniform-net extension includes one approximation error for each risk. -/
theorem net_uniform_deviation {Θ G : Type*} (P E : Θ → ℝ) (center : G → Θ)
    (near : Θ → G → Prop) {a t : ℝ}
    (hcover : ∀ θ, ∃ g, near θ g)
    (hP : ∀ θ g, near θ g → |P θ - P (center g)| ≤ a)
    (hE : ∀ θ g, near θ g → |E θ - E (center g)| ≤ a)
    (hgrid : ∀ g, |E (center g) - P (center g)| ≤ t) :
    ∀ θ, |E θ - P θ| ≤ t + 2 * a := by
  intro θ
  obtain ⟨g, hg⟩ := hcover θ
  have hp := abs_le.mp (hP θ g hg)
  have he := abs_le.mp (hE θ g hg)
  have hn := abs_le.mp (hgrid g)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform risk control covers the entire argmin set, not only one selected minimizer. -/
theorem argmin_risk_confidence {Θ : Type*} (P E : Θ → ℝ) {ε : ℝ}
    (hdev : ∀ θ, |E θ - P θ| ≤ ε) :
    (∀ θ, (∀ v, P θ ≤ P v) → ∀ v, E θ ≤ E v + 2 * ε) ∧
    (∀ θ θstar, (∀ v, E θ ≤ E v + 2 * ε) →
      P θ ≤ P θstar + 4 * ε) := by
  constructor
  · intro θ hmin v
    have hθ := abs_le.mp (hdev θ)
    have hv := abs_le.mp (hdev v)
    have hm := hmin v
    linarith
  · intro θ θstar hkeep
    have hθ := abs_le.mp (hdev θ)
    have hs := abs_le.mp (hdev θstar)
    have hk := hkeep θstar
    linarith

/-- Exact cell rule: no population minimizer is lost on the finite-grid good event. -/
theorem confidence_cells_cover {Θ G : Type*} (P : Θ → ℝ) (E lo hi : G → ℝ)
    (center : G → Θ) (near : Θ → G → Prop) {a t : ℝ}
    (hcover : ∀ θ, ∃ g, near θ g)
    (hlocal : ∀ θ g, near θ g → |P θ - P (center g)| ≤ a)
    (hgrid : ∀ g, |E g - P (center g)| ≤ t)
    (hinterval : ∀ g, lo g ≤ E g ∧ E g ≤ hi g) :
    ∀ θstar, (∀ θ, P θstar ≤ P θ) → θstar ∈ confidenceCells near lo hi t a := by
  intro θstar hmin
  obtain ⟨g, hg⟩ := hcover θstar
  refine ⟨g, hg, ?_⟩
  intro h
  have hloc := abs_le.mp (hlocal θstar g hg)
  have hcg := abs_le.mp (hgrid g)
  have hch := abs_le.mp (hgrid h)
  have hig := hinterval g
  have hih := hinterval h
  have hm := hmin (center h)
  linarith

/-- Every retained cell also has a quantitative population-risk certificate. -/
theorem confidence_cells_excess {Θ G : Type*} (P : Θ → ℝ) (E lo hi : G → ℝ)
    (center : G → Θ) (near : Θ → G → Prop) {a t η : ℝ}
    (hcover : ∀ θ, ∃ g, near θ g)
    (hlocal : ∀ θ g, near θ g → |P θ - P (center g)| ≤ a)
    (hgrid : ∀ g, |E g - P (center g)| ≤ t)
    (hinterval : ∀ g, lo g ≤ E g ∧ E g ≤ hi g)
    (hwidth : ∀ g, hi g - lo g ≤ η) :
    ∀ θ θstar, θ ∈ confidenceCells near lo hi t a →
      P θ ≤ P θstar + 4 * t + 3 * a + 2 * η := by
  rintro θ θstar ⟨g, hg, hkeep⟩
  obtain ⟨h, hh⟩ := hcover θstar
  have hlocg := abs_le.mp (hlocal θ g hg)
  have hloch := abs_le.mp (hlocal θstar h hh)
  have hcg := abs_le.mp (hgrid g)
  have hch := abs_le.mp (hgrid h)
  have hig := hinterval g
  have hih := hinterval h
  have hwg := hwidth g
  have hwh := hwidth h
  have hk := hkeep h
  linarith

/-- A model-specific margin converts the risk certificate into a geometric one. -/
theorem confidence_cells_margin {Θ G : Type*} (P : Θ → ℝ) (θstar : Θ)
    (near : Θ → G → Prop) (lo hi : G → ℝ) (t a η : ℝ)
    (distanceToTarget : Θ → ℝ) {r gap : ℝ}
    (hregret : ∀ θ ∈ confidenceCells near lo hi t a,
      P θ ≤ P θstar + 4 * t + 3 * a + 2 * η)
    (hmargin : ∀ θ, r ≤ distanceToTarget θ → P θstar + gap ≤ P θ)
    (hgap : 4 * t + 3 * a + 2 * η < gap) :
    ∀ θ ∈ confidenceCells near lo hi t a, distanceToTarget θ < r := by
  intro θ hθ
  by_contra hn
  have hm := hmargin θ (le_of_not_gt hn)
  have hr := hregret θ hθ
  linarith

open scoped NNReal
open MeasureTheory ProbabilityTheory

/-- Two-sided sub-Gaussian tail bound, with the actual measure in the conclusion. -/
theorem subgaussian_absolute_tail {Ω : Type*} [instMeasurableSpaceΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [instIsProbabilityMeasureμ : IsProbabilityMeasure μ] (Z : Ω → ℝ) {c : ℝ≥0}
    (hZ : HasSubgaussianMGF Z c μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t < |Z ω|} ≤ 2 * Real.exp (-t ^ 2 / (2 * c)) := by
  have hsub : {ω | t < |Z ω|} ⊆ {ω | t ≤ Z ω} ∪ {ω | t ≤ (-Z) ω} := by
    intro ω hω
    by_cases hz : 0 ≤ Z ω
    · exact Or.inl (le_of_lt (by simpa [abs_of_nonneg hz] using hω))
    · exact Or.inr (le_of_lt (by simpa [abs_of_neg (lt_of_not_ge hz)] using hω))
  have hp := hZ.measure_ge_le ht
  have hm := hZ.neg.measure_ge_le ht
  calc
    μ.real {ω | t < |Z ω|} ≤ μ.real ({ω | t ≤ Z ω} ∪ {ω | t ≤ (-Z) ω}) :=
      measureReal_mono hsub
    _ ≤ μ.real {ω | t ≤ Z ω} + μ.real {ω | t ≤ (-Z) ω} := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-t ^ 2 / (2 * c)) := by linarith

set_option maxHeartbeats 500000 in
/-- Hoeffding's inequality for a centered bounded empirical average. -/
theorem bounded_average_tail {Ω : Type*} [instMeasurableSpaceΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [instIsProbabilityMeasureμ : IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    (Y : Fin n → Ω → ℝ) {B t : ℝ} (hB : 0 < B) (ht : 0 ≤ t)
    (hindep : iIndepFun Y μ) (hmeas : ∀ i, AEMeasurable (Y i) μ)
    (hbound : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc 0 B) :
    μ.real {ω | t < |centeredAverage μ Y ω|} ≤
      2 * Real.exp (-2 * n * t ^ 2 / B ^ 2) := by
  classical
  let c : ℝ≥0 := (‖B - 0‖₊ / 2) ^ 2
  have hsubG (i : Fin n) : HasSubgaussianMGF (fun ω => Y i ω - ∫ z, Y i z ∂μ) c μ :=
    hasSubgaussianMGF_of_mem_Icc (hmeas i) (hbound i)
  have hindep' : iIndepFun (fun i ω => Y i ω - ∫ z, Y i z ∂μ) μ := by
    exact hindep.comp (fun i x => x - ∫ z, Y i z ∂μ) (fun _ => by fun_prop)
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hindep'
    (s := Finset.univ) (c := fun _ => c) (fun i _ => hsubG i)
  have havg := hsum.const_mul (1 / (n : ℝ))
  have htail := subgaussian_absolute_tail μ _ havg ht
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hBR : B ≠ 0 := ne_of_gt hB
  have hc : (c : ℝ) = (B / 2) ^ 2 := by
    simp [c, Real.norm_eq_abs, abs_of_pos hB]
  have htail' : μ.real {ω | t < |centeredAverage μ Y ω|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ((1 / (n : ℝ)) ^ 2 * ((n : ℝ) * (c : ℝ))))) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_apply] at htail
    have hcN : (((n : ℝ≥0) : ℝ)) = n := by simp
    have hp : ((⟨(1 / (n : ℝ)) ^ 2, sq_nonneg _⟩ * ((n : ℝ≥0) * c) : ℝ≥0) : ℝ) =
        (1 / (n : ℝ)) ^ 2 * ((n : ℝ) * (c : ℝ)) := by
      change (1 / (n : ℝ)) ^ 2 * (((n : ℝ≥0) : ℝ) * (c : ℝ)) = _
      rw [hcN]
    rw [hp] at htail
    simpa only [centeredAverage, one_div, div_eq_mul_inv, mul_one, hcN, mul_comm] using htail
  calc
    μ.real {ω | t < |centeredAverage μ Y ω|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ((1 / (n : ℝ)) ^ 2 * ((n : ℝ) * (c : ℝ))))) := htail'
    _ = 2 * Real.exp (-2 * n * t ^ 2 / B ^ 2) := by
      rw [hc]
      congr 2
      field_simp [hnR, hBR]
      <;> ring

/-- Centering by individual expectations equals empirical loss minus population risk
when all sample coordinates have that population risk. -/
theorem centered_average_common_mean {Ω : Type*} [instMeasurableSpaceΩ : MeasurableSpace Ω]
    (μ : Measure Ω) {n : ℕ} (hn : 0 < n) (Y : Fin n → Ω → ℝ) (m : ℝ)
    (hmean : ∀ i, (∫ z, Y i z ∂μ) = m) :
    ∀ ω, centeredAverage μ Y ω = (∑ i, Y i ω) / n - m := by
  intro ω
  simp only [centeredAverage, hmean, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  field_simp [hnR]
  <;> ring

/-- Finite union bound over all grid configurations, with no independence between them. -/
theorem finite_grid_tail {Ω G : Type*} [instMeasurableSpaceΩ : MeasurableSpace Ω] [instFintypeG : Fintype G]
    (μ : Measure Ω) [instIsProbabilityMeasureμ : IsProbabilityMeasure μ] (error : G → Ω → ℝ) (t b : ℝ)
    (htail : ∀ g, μ.real {ω | t < |error g ω|} ≤ b) :
    μ.real {ω | ∃ g, t < |error g ω|} ≤ Fintype.card G * b := by
  have hset : {ω | ∃ g, t < |error g ω|} = ⋃ g, {ω | t < |error g ω|} := by
    ext ω
    simp
  rw [hset]
  calc
    μ.real (⋃ g, {ω | t < |error g ω|}) ≤ ∑ g, μ.real {ω | t < |error g ω|} :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _g : G, b := Finset.sum_le_sum (fun g _ => htail g)
    _ = Fintype.card G * b := by simp

/-- The finite-grid event gives simultaneous coverage of every population minimizer,
even when minimizers or numerical intervals depend nonuniquely on the data. -/
theorem confidence_cells_coverage_probability {Ω Θ G : Type*}
    [instMeasurableSpaceΩ : MeasurableSpace Ω] [instFintypeG : Fintype G] (μ : Measure Ω) [instIsProbabilityMeasureμ : IsProbabilityMeasure μ]
    (P : Θ → ℝ) (E lo hi : Ω → G → ℝ) (center : G → Θ)
    (near : Θ → G → Prop) {a t b : ℝ}
    (hcover : ∀ θ, ∃ g, near θ g)
    (hlocal : ∀ θ g, near θ g → |P θ - P (center g)| ≤ a)
    (hinterval : ∀ ω g, lo ω g ≤ E ω g ∧ E ω g ≤ hi ω g)
    (htail : ∀ g, μ.real {ω | t < |E ω g - P (center g)|} ≤ b) :
    μ.real {ω | ¬ ∀ θstar, (∀ θ, P θstar ≤ P θ) →
      θstar ∈ confidenceCells near (lo ω) (hi ω) t a} ≤ Fintype.card G * b := by
  have hsub : {ω | ¬ ∀ θstar, (∀ θ, P θstar ≤ P θ) →
      θstar ∈ confidenceCells near (lo ω) (hi ω) t a} ⊆
      {ω | ∃ g, t < |E ω g - P (center g)|} := by
    intro ω hω
    by_contra hnot
    have hgrid : ∀ g, |E ω g - P (center g)| ≤ t := by
      intro g
      exact le_of_not_gt (fun hg => hnot ⟨g, hg⟩)
    exact hω (confidence_cells_cover P (E ω) (lo ω) (hi ω) center near
      hcover hlocal hgrid (hinterval ω))
  exact (measureReal_mono hsub).trans (finite_grid_tail μ _ t b htail)

/-- End-to-end finite-sample coverage: bounded independent observations, literal
empirical averages, numerical intervals, and a geometric net imply the stated bound. -/
theorem bounded_loss_confidence_coverage {Ω Θ G : Type*}
    [instMeasurableSpaceΩ : MeasurableSpace Ω] [instFintypeG : Fintype G] (μ : Measure Ω) [instIsProbabilityMeasureμ : IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) (Y : G → Fin n → Ω → ℝ)
    (P : Θ → ℝ) (lo hi : Ω → G → ℝ) (center : G → Θ)
    (near : Θ → G → Prop) {a t B : ℝ} (hB : 0 < B) (ht : 0 ≤ t)
    (hcover : ∀ θ, ∃ g, near θ g)
    (hlocal : ∀ θ g, near θ g → |P θ - P (center g)| ≤ a)
    (hindep : ∀ g, iIndepFun (Y g) μ)
    (hmeas : ∀ g i, AEMeasurable (Y g i) μ)
    (hbound : ∀ g i, ∀ᵐ ω ∂μ, Y g i ω ∈ Set.Icc 0 B)
    (hmean : ∀ g i, (∫ z, Y g i z ∂μ) = P (center g))
    (hinterval : ∀ ω g, lo ω g ≤ (∑ i, Y g i ω) / n ∧
      (∑ i, Y g i ω) / n ≤ hi ω g) :
    μ.real {ω | ¬ ∀ θstar, (∀ θ, P θstar ≤ P θ) →
      θstar ∈ confidenceCells near (lo ω) (hi ω) t a} ≤
        2 * Fintype.card G * Real.exp (-2 * n * t ^ 2 / B ^ 2) := by
  have htail (g : G) :
      μ.real {ω | t < |(∑ i, Y g i ω) / n - P (center g)|} ≤
        2 * Real.exp (-2 * n * t ^ 2 / B ^ 2) := by
    have h := bounded_average_tail μ hn (Y g) hB ht (hindep g) (hmeas g) (hbound g)
    simpa only [centered_average_common_mean μ hn (Y g) (P (center g)) (hmean g)] using h
  have h := confidence_cells_coverage_probability μ P
    (fun ω g => (∑ i, Y g i ω) / n) lo hi center near
    hcover hlocal hinterval htail
  calc
    _ ≤ Fintype.card G * (2 * Real.exp (-2 * n * t ^ 2 / B ^ 2)) := h
    _ = 2 * Fintype.card G * Real.exp (-2 * n * t ^ 2 / B ^ 2) := by ring

end SpiderPCA
